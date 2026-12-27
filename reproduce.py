#!/usr/bin/env python3
"""Replay the two fixed Clique32 theorems with already installed Lean 4.35 dependencies."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = ('Clique32Defs', 'Clique32Rows', 'Clique32', 'Clique32Exact')
PREFIX = 'ThreeWeight.General.Clique32.'
NAMES = ('constraints_iff', 'twelve_distinct')
ROOTS = [PREFIX + s for s in NAMES]
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
AUDIT = [PREFIX + s for s in ('mem_rows', 'rows_length', 'complete')] + ROOTS
LEAN_REV = 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc'
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
BASE_CFG = dict(challenge_module='Challenge', solution_module=MODULES[-1],
                theorem_names=ROOTS, permitted_axioms=AXIOMS)
FULL_CFG = dict(BASE_CFG, external_kernels={
    'con-ron': ['con-ron', '--verified', '--jobs=1'], 'nanoda': ['nanoda_bin']})
EXPORT = (['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] + ROOTS + AXIOMS +
          ('Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor '
           'Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String '
           'String.mk Char optParam autoParam semiOutParam outParam').split())
CASES = {
    'reference': None,
    'wrong-connective': (' ↔ ', ' ∧ ', ROOTS[0]),
    'wrong-length': ('length = 12', 'length = 11', ROOTS[1]),
    'missing-nodup': (' ∧ solutions.Nodup', '', ROOTS[1]),
    'wrong-total': (' = 1023', ' = 1022', PREFIX + 'RowConstraints'),
}
FILES = {m + '.lean' for m in MODULES} | {
    'Challenge.lean', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json', 'comparator.json',
    'README.md', 'LICENSE', 'reproduce.py', 'verify.py'}
PINS = {
    'Clique32Defs.lean': 'fe3aa035892d50654abaf5c2a67b61113729918920ae1248176f3417423a6bcb',
    'Clique32Rows.lean': '438330370ec5e0116405a96714f5880db65c25e547138b7442bb6999861154fe',
    'Clique32.lean': '666eae1a89397bd833f9b667f71acd6067a310ee5772af637a140338a962d37e',
    'Clique32Exact.lean': '88854bc1cc012305ad4fc376bcac6333b3d5ff272c06c4cc2d1b1148b534dcba',
    'lake-manifest.json': '3f4f14c8438ea1d3b0a67cbe9e0b031eb0a6694874cbdef97e4bd780757a5b4d',
    'LICENSE': 'a237b4620ed75576f605a82b37cbb54d2511848463b7cbb8e865475c6a98ddf5',
}
FINITE = 'bc2f046f05053370e0b4949f32b4269b22b8cbe941196d6d8b2e89b236b0b0c9'


def ensure(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def dump(obj):
    return (json.dumps(obj, sort_keys=True, indent=2) + '\n').encode()


def put(path, data):
    with path.open('xb') as f:
        f.write(data if isinstance(data, bytes) else data.encode())


def content(path):
    ensure(path.is_file() and not path.is_symlink(), str(path))
    return path.read_bytes()


def manifest(root):
    data = content(root / 'SHA256SUMS')
    found = {}
    for line in data.decode('ascii').splitlines():
        h, name = line.split('  ', 1)
        ensure(name in FILES and name not in found, 'unexpected or duplicate entry ' + name)
        ensure(digest(content(root / name)) == h, 'changed ' + name)
        found[name] = h
    ensure(found.keys() == FILES and all(found[n] == h for n, h in PINS.items()), 'source set')
    ensure({f.name for f in root.glob('*.lean')} == {n for n in FILES if n.endswith('.lean')},
           'unexpected Lean modules')
    ensure(json.loads(content(root / 'comparator.json')) == BASE_CFG, 'comparator configuration')
    ensure(content(root / 'lean-toolchain') == b'leanprover/lean4:v4.35.0\n', 'toolchain')
    m = json.loads(content(root / 'lake-manifest.json'))
    ensure([p['rev'] for p in m['packages'] if p['name'] == 'mathlib'] == [MATHLIB], 'Mathlib')
    return digest(data)


def fragment(text, start, end):
    ensure(text.count(start) == 1, start)
    tail = text.split(start, 1)[1]
    ensure(end in tail, end)
    return ''.join(tail.split(end, 1)[0].split())


def interface(challenge, solution):
    """Check the finite hypothesis list independently of the two proof terms."""
    imports = re.findall(r'(?m)^(?:public )?import (.*)$', challenge)
    ensure(imports == ['Clique32Defs'] and challenge.count('sorry') == 2, 'challenge dependencies')
    ensure('namespace ' + PREFIX[:-1] + '\n' in challenge, 'namespace')
    terms = ['a∈reps', 'b<c', 'c<d', 'd<e', 'a^^^b^^^c^^^d^^^e=1023']
    terms += ['Valid' + a for a in 'abcde']
    terms += ['Valid(' + a + '^^^' + b + ')' for a, b in combinations('abcde', 2)]
    for text, end in [(challenge, '\ntheorem '), (solution, '\ninstance ')]:
        ensure(fragment(text, 'def RowConstraints (a b c d e : ℕ) : Prop :=', end) == '∧'.join(terms),
               'row predicate')
        ensure(fragment(text, 'theorem constraints_iff ', ':=') ==
               '{abcde:ℕ}:RowConstraintsabcde↔(a,b,c,d,e)∈solutions', 'equivalence type')
        ensure(fragment(text, 'theorem twelve_distinct', ':=') ==
               ':solutions.length=12∧solutions.Nodup', 'length and uniqueness type')
    ensure(re.findall(r'(?m)^theorem (\w+)', challenge) == list(NAMES), 'challenge names')


def controls(challenge):
    """Direct Lean tests use exactly the declarations in Challenge and the two solution terms."""
    variants = {'reference': challenge}
    for name, edit in CASES.items():
        if edit:
            old, new, _ = edit
            ensure(challenge.count(old) == 1, 'edit ' + name)
            variants[name] = challenge.replace(old, new)
    ensure(len(set(variants.values())) == len(CASES), 'duplicate challenge')
    header = 'module\nimport Clique32Exact\nopen ThreeWeight.General.Clique32\n\n'
    pos, neg = header, header
    rows = {}
    for j, label in enumerate(['wrong-connective', 'wrong-length']):
        name = NAMES[j]
        def spec(text):
            hit = re.search(r'(?ms)^theorem ' + name + r' (.*?)(?= := by sorry$)', text)
            ensure(hit, 'missing ' + name)
            return hit[1]
        proof = ('@' + ROOTS[j] + ' a b c d e') if j == 0 else ROOTS[j]
        pos += 'example ' + spec(challenge) + ' :=\n  ' + proof + '\n\n'
        neg += 'example ' + spec(variants[label]) + ' :=\n  ' + proof + '\n\n'
        rows[len(neg.rstrip().splitlines())] = name
    ensure(len(rows) == 2, 'negative locations')
    audit = 'module\nimport Clique32Exact\n' + ''.join('#print axioms ' + s + '\n' for s in AUDIT)
    generated = {'Audit.lean': audit, 'Positive.lean': pos, 'Negative.lean': neg}
    for label, text in variants.items():
        generated[label + '/Challenge.lean'] = text
    return generated, rows


def static():
    h = manifest(HERE)
    challenge = content(HERE / 'Challenge.lean').decode()
    interface(challenge, content(HERE / 'Clique32Exact.lean').decode())
    for name in MODULES:
        data = content(HERE / (name + '.lean')).decode()
        ensure(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx|trustCompiler|run_tac|extern)\b',
                             data) and 'import Challenge' not in data, name)
    tests, rows = controls(challenge)
    b = subprocess.check_output([sys.executable, '-IB', str(HERE / 'verify.py')], cwd=HERE)
    ensure(digest(b) == FINITE, 'finite replay')
    summary = dict(manifest=h, roots=ROOTS, finite_sha256=digest(b), mode='static',
                   generated={n: digest(v.encode()) for n, v in tests.items()},
                   changed_type_lines={str(k): v for k, v in rows.items()})
    return summary, b, tests, rows


def check_axioms(text):
    results = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        ensure(m and m[1] not in results, 'axiom line ' + line)
        supplied = m[2].split(', ') if m[2] else []
        ensure(len(set(supplied)) == len(supplied) and set(supplied) <= set(AXIOMS), line)
        results[m[1]] = supplied
    ensure(list(results) == AUDIT and set(results[ROOTS[0]]) == set(AXIOMS) and not results[ROOTS[1]],
           'wrong axiom scope')
    return results


def check_negative(text, rows):
    errors = [json.loads(line) for line in text.splitlines()]
    ensure(Counter(e['pos']['line'] for e in errors) == Counter(rows.keys()), 'negative locations')
    for err in errors:
        line = err['pos']['line']
        msg = err['data']
        ensure(Path(err['fileName']).name == 'Negative.lean' and err['severity'] == 'error'
               and msg.startswith('Type mismatch\n') and re.search(r'\b' + rows[line] + r'\b', msg)
               and '\nhas type\n' in msg and '\nbut is expected to have type\n' in msg, msg)
        actual, expected = msg.split('\nhas type\n', 1)[1].split('\nbut is expected to have type\n', 1)
        if rows[line] == 'constraints_iff':
            ensure('↔' in actual and '∧' in expected, 'connective diagnostic')
        else:
            ensure('12' in actual and '11' in expected, 'length diagnostic')


def check_challenge(text, source):
    locations = [i for i, line in enumerate(source.splitlines(), 1) if line.startswith('theorem ')]
    items = [json.loads(line) for line in text.splitlines()]
    ensure(len(items) == len(locations) == 2 and sorted(m['pos']['line'] for m in items) == locations,
           'challenge warnings')
    ensure(all(Path(m['fileName']).name == 'Challenge.lean' and m['severity'] == 'warning'
               and 'declaration uses' in m['data'] and 'sorry' in m['data'] for m in items),
           'unexpected diagnostics')


def inspect_export(path, challenge):
    """Inspect independently exported names, declaration tags and axioms before comparison."""
    labels = {0: ''}
    axioms = set()
    declared = {}
    n = 0
    h = sha256()
    with path.open('rb') as f:
        for i, line in enumerate(f, 1):
            h.update(line)
            o = json.loads(line)
            if i == 1:
                meta = o['meta']
                ensure(meta['lean']['version'] == '4.35.0' and meta['lean']['githash'] == LEAN_REV
                       and meta['format']['version'] == '3.1.0', 'export metadata')
            elif 'in' in o:
                part = o.get('str') or o['num']
                parent = labels[part['pre']]
                tail = str(part['str'] if 'str' in part else part['i'])
                ensure(o['in'] not in labels, 'duplicate name index')
                labels[o['in']] = (parent + '.' if parent else '') + tail
            elif 'ie' not in o and 'il' not in o:
                ((kind, val),) = o.items()
                ensure(kind in ('def', 'thm', 'axiom', 'quot', 'inductive', 'opaque'), 'record tag')
                n += 1
                if kind == 'inductive':
                    continue
                name = labels[val['name']]
                if kind == 'axiom':
                    axioms.add(name)
                if name.startswith(PREFIX):
                    ensure(name not in declared, 'duplicate ' + name)
                    declared[name] = kind
    ensure(axioms == set(AXIOMS) | ({'sorryAx'} if challenge else set()), 'exported axioms')
    for root in ROOTS:
        ensure(declared.get(root) == 'thm', root + ' missing from export')
    for suffix in ('Valid', 'reps', 'solutions', 'RowConstraints'):
        ensure(declared.get(PREFIX + suffix) == 'def', 'missing definition ' + suffix)
    for suffix in ('complete', 'mem_rows'):
        key = PREFIX + suffix
        ensure((key not in declared) if challenge else (declared.get(key) == 'thm'), 'closure ' + key)
    return dict(sha256=h.hexdigest(), records=n, targets=ROOTS, axioms=sorted(axioms))


def expected_error(case):
    target = CASES[case][2]
    category = ('Challenge and solution theorem statement do not match:' if target in ROOTS
                else 'Const does not match between challenge and target')
    return "error: " + category + " '" + target + "'\n"


def comparison(case, code, text):
    if case != 'reference':
        ensure(code == 1 and text == expected_error(case), 'wrong rejection for ' + case + '\n' + text)
        return dict(rejected_at=CASES[case][2], exit_code=code)
    lines = text.splitlines()
    ensure(code == 0 and lines.count('Your solution is okay!') == 1, 'reference comparison')
    for engine in ('con-ron', 'nanoda', 'Lean default'):
        ensure(lines.count(engine + ' kernel accepts the solution') == 1, engine)
    hits = re.findall(r'(?m)^con-ron: accepted ([1-9]\d*) declarations \(--verified\)$', text)
    ensure(len(hits) == 1 and not re.search('error:|rejected|panic|failure|failed|timeout|warning:', text, re.I),
           'comparison output')
    return dict(con_ron_verified=int(hits[0]), kernels=['con-ron', 'nanoda', 'Lean default'], exit_code=code)


def dependencies():
    """Only use dependency libraries. No prior project build or solution enters the challenge."""
    packages = {p['name'] for p in json.loads(content(HERE / 'lake-manifest.json'))['packages']}
    libs = []
    for raw in os.environ.get('LEAN_PATH', '').split(os.pathsep):
        if not raw:
            continue
        path = Path(raw).resolve()
        if not path.is_dir():
            continue
        if path.name in packages or (path.parts[-4:] == ('.lake', 'build', 'lib', 'lean')
                                     and len(path.parts) > 4 and path.parts[-5] in packages):
            for mod in (*MODULES, 'Challenge'):
                ensure(not (path / (mod + '.olean')).exists(), 'project module in dependency path')
            if path not in libs:
                libs.append(path)
    ensure(any((p / 'Mathlib/Data/List/Basic.olean').is_file() for p in libs),
           'supply the pinned built packages in LEAN_PATH or use lake env')
    return libs


def execute(out, mode, data):
    import shutil
    meta, finite, generated, _ = data
    tools = ['lean', 'leanchecker']
    if mode == 'full':
        tools.extend(['leanexport', 'lake', 'con-ron', 'nanoda_bin', 'bwrap'])
    for tool in tools:
        ensure(shutil.which(tool), 'missing ' + tool)
    libs = dependencies()
    out.mkdir(mode=0o700)
    base, proof, logs = out / 'base', out / 'proof', out / 'logs'
    for d in (base, proof, logs):
        d.mkdir()
    put(out / 'static.json', dump(meta))
    put(out / 'finite.json', finite)
    for name, text in generated.items():
        target = out / name
        target.parent.mkdir(exist_ok=True)
        put(target, text)
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS='1', RAYON_NUM_THREADS='1', OMP_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
    env.pop('LEAN_SRC_PATH', None)

    def run(label, command, cwd, paths, *, expected=0, export=None):
        print(label, flush=True)
        local = env.copy()
        if paths is None:
            local.pop('LEAN_PATH', None)
        else:
            local['LEAN_PATH'] = os.pathsep.join(str(p) for p in [*paths, *libs])
        log = logs / (label + '.log')
        with log.open('xb') as stream:
            if export is None:
                rc = subprocess.run(command, stdin=subprocess.DEVNULL, cwd=cwd, env=local,
                                    stdout=stream, stderr=subprocess.STDOUT).returncode
            else:
                with export.open('xb') as output:
                    rc = subprocess.run(command, stdin=subprocess.DEVNULL, cwd=cwd, env=local,
                                        stdout=output, stderr=stream).returncode
        put(logs / (label + '.exit'), str(rc) + '\n')
        ensure(rc == expected, f'{label} exit {rc}, expected {expected}. See {log}')
        return log.read_text()

    version = run('version', ['lean', '--version'], out, [])
    ensure('version 4.35.0,' in version and LEAN_REV in version, 'Lean version')
    lean = ['lean', '-j1', '-DwarningAsError=true']
    for mod in MODULES:
        dest = base if mod == MODULES[0] else proof
        put(dest / (mod + '.lean'), content(HERE / (mod + '.lean')))
        run('build-' + mod, [*lean, '-o', mod + '.olean', mod + '.lean'], dest, [proof, base])
    run('replay', ['leanchecker', '--verbose', *MODULES], proof, [proof, base])
    run('axioms', [*lean, 'Audit.lean'], out, [proof, base])
    run('positive', [*lean, 'Positive.lean'], out, [proof, base])
    run('negative', ['lean', '-j1', '--json', 'Negative.lean'], out, [proof, base], expected=1)
    cases = CASES if mode == 'full' else ['reference']
    for case in cases:
        here = out / case
        run('build-' + case, ['lean', '-j1', '--json', '-o', 'Challenge.olean', 'Challenge.lean'],
            here, [here, base])
    core_result(out, mode, data)
    if mode == 'full':
        compare = out / 'comparison'
        compare.mkdir()
        put(compare / 'external.json', dump(FULL_CFG))
        exports = {}
        for case in ['proof', *CASES]:
            is_proof = case == 'proof'
            mod = MODULES[-1] if is_proof else 'Challenge'
            here = out / case
            path = here / 'output.ndjson'
            run('export-' + case, ['leanexport', mod, '--', *EXPORT], here, [here, base], export=path)
            exports[case] = inspect_export(path, not is_proof)
        ensure(len({x['sha256'] for x in exports.values()}) == len(exports), 'duplicate exports')
        put(out / 'exports.json', dump(exports))
        for case in CASES:
            rc = 0 if case == 'reference' else 1
            cmd = ['lake', 'comparator', '--config=external.json',
                   '--challenge-from-export=' + str(out / case / 'output.ndjson'),
                   '--solution-from-export=' + str(proof / 'output.ndjson')]
            text = run('compare-' + case, cmd, compare, None, expected=rc)
            comparison(case, rc, text)


def log(out, name, expected=0):
    logs = out / 'logs'
    ensure(content(logs / (name + '.exit')) == (str(expected) + '\n').encode(), name)
    return content(logs / (name + '.log')).decode()


def core_result(out, mode, data):
    meta, finite, generated, rows = data
    ensure(content(out / 'static.json') == dump(meta) and content(out / 'finite.json') == finite,
           'inputs or numerical result')
    ensure(manifest(HERE) == meta['manifest'], 'source changed')
    for path, text in generated.items():
        ensure(content(out / path) == text.encode(), 'generated ' + path)
    version = log(out, 'version')
    ensure('version 4.35.0,' in version and LEAN_REV in version, 'Lean version')
    for mod in MODULES:
        root = out / ('base' if mod == MODULES[0] else 'proof')
        ensure(content(root / (mod + '.lean')) == content(HERE / (mod + '.lean')), mod)
        ensure(content(root / (mod + '.olean')) and not log(out, 'build-' + mod).strip(), mod + ' build')
    ensure(Counter(log(out, 'replay').splitlines()) == Counter('replaying ' + s for s in MODULES),
           'module replay')
    axioms = check_axioms(log(out, 'axioms'))
    ensure(not log(out, 'positive').strip(), 'positive examples')
    check_negative(log(out, 'negative', 1), rows)
    for case in (CASES if mode == 'full' else ['reference']):
        ensure(content(out / case / 'Challenge.olean'), 'challenge object')
        check_challenge(log(out, 'build-' + case), generated[case + '/Challenge.lean'])
    return dict(lean=version.strip(), mode=mode, manifest=meta['manifest'], finite=meta['finite_sha256'],
                replayed=list(MODULES), axioms=axioms, positive=len(ROOTS), negative=len(rows))


def output_hashes(out):
    found = {}
    for path in out.rglob('*'):
        ensure(not path.is_symlink(), 'unexpected link')
        if path.is_file() and path != out / 'receipt.json':
            found[str(path.relative_to(out))] = digest(content(path))
    return found


def record(out, mode, data):
    ensure(mode in ('core', 'full'), 'receipt mode')
    result = core_result(out, mode, data)
    if mode == 'full':
        ensure(content(out / 'comparison/external.json') == dump(FULL_CFG), 'kernel config')
        exports = {}
        for case in ['proof', *CASES]:
            ensure(not log(out, 'export-' + case).strip(), 'export diagnostics')
            exports[case] = inspect_export(out / case / 'output.ndjson', case != 'proof')
        ensure(len({x['sha256'] for x in exports.values()}) == len(exports), 'duplicate exports')
        ensure(content(out / 'exports.json') == dump(exports), 'export inventory')
        result['comparisons'] = {}
        for case in CASES:
            rc = 0 if case == 'reference' else 1
            result['comparisons'][case] = comparison(case, rc, log(out, 'compare-' + case, rc))
        result['exports'] = exports
    result['files'] = output_hashes(out)
    return result


def main():
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['static', 'core', 'full', 'check'])
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    if args.mode == 'static':
        ensure(args.out is None, 'static mode has no output directory')
        print(dump(static()[0]).decode(), end='')
        return
    ensure(args.out and not args.out.is_symlink(), 'provide --out DIRECTORY')
    out = args.out.resolve()
    if args.mode != 'check':
        ensure(not out.exists(), 'use a new output directory')
    data = static()
    if args.mode == 'check':
        receipt = content(out / 'receipt.json')
        mode = json.loads(receipt)['mode']
        ensure(receipt == dump(record(out, mode, data)), 'receipt mismatch')
        print('Rechecked saved ' + mode + ' outputs. No Lean command was run.')
    else:
        execute(out, args.mode, data)
        receipt = dump(record(out, args.mode, data))
        put(out / 'receipt.json', receipt)
        print('Completed ' + args.mode + ' replay.')
    print('Receipt SHA256', digest(receipt))


if __name__ == '__main__':
    main()

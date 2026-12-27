#!/usr/bin/python3 -IB
"""Check the fixed row table and the two statements by a separate finite enumeration."""
import ast
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

SRC = Path(__file__).resolve().parent
PIN = {
    'Clique32Defs.lean': 'fe3aa035892d50654abaf5c2a67b61113729918920ae1248176f3417423a6bcb',
    'Clique32Rows.lean': '438330370ec5e0116405a96714f5880db65c25e547138b7442bb6999861154fe',
    'Clique32.lean': '666eae1a89397bd833f9b667f71acd6067a310ee5772af637a140338a962d37e',
    'Clique32Exact.lean': '88854bc1cc012305ad4fc376bcac6333b3d5ff272c06c4cc2d1b1148b534dcba'
}
LIMIT = 1 << 19
HIGH = 1047552
TOTAL = 1023


def require(cond, what):
    if not cond:
        raise ValueError(what)


def read(name):
    p = SRC / name
    require(p.resolve() == p and p.is_file(), name + ' path')
    raw = p.read_bytes()
    require(sha256(raw).hexdigest() == PIN[name], name + ' fingerprint')
    return raw.decode('utf-8')


def digest(sequence):
    return sha256(json.dumps(sequence, separators=(',', ':')).encode('ascii')).hexdigest()


def table(text, name):
    # The fixed files have simple digit-only list and tuple literals on indented lines.
    m = re.search(r'(?m)^(?:private )?def ' + name + r' : [^\n]+ :=\n((?:  [^\n]+\n)+)', text)
    require(m is not None, name)
    data = m[1].strip()
    require(re.fullmatch(r'[\s0-9,()\[\]]+', data), name + ' grammar')
    result = ast.literal_eval(data)
    require(type(result) is list, name + ' type')
    return result


def support(n, weight):
    return [sum(1 << i for i in indices) for indices in combinations(range(n), weight)]


def mask_data(defs):
    points = table(defs, 'P')
    require(len(points) == len(set(points)) == 20 and all(0 <= p < 32 for p in points), 'P')
    # Derive the fifteen masks using five bit planes and an empty pivot.
    columns = [sum(((pt >> i) & 1) << j for j, pt in enumerate(points)) for i in range(5)]
    masks = [u ^ v for u, v in combinations(columns + [0], 2)]
    require(masks == table(defs, 'masks'), 'ordered masks')
    require(sum((pt.bit_count() & 1) << j for j, pt in enumerate(points)) == HIGH, 'six-set parity')
    require(all(m.bit_count() == 10 for m in [HIGH] + masks), 'mask weights')
    packed = int(re.search(r'def pop5 .*? := \(([0-9]+) >>> \(3\*x\)\) % 8', defs)[1])
    lut = [(packed >> (3 * i)) & 7 for i in range(32)]
    require(lut == [i.bit_count() for i in range(32)], 'five-bit population table')
    require(all(lut[x & 31] + lut[x >> 5] == x.bit_count() for x in range(1024)), 'ten-bit halves')
    return columns, masks


def valid(x, masks):
    return (0 <= x < LIMIT and x.bit_count() == 10
            and (x ^ HIGH).bit_count() in (8, 12)
            and all((x ^ m).bit_count() in (8, 12) for m in masks))


def row_data(source, columns, masks):
    # Weight ten and the high-half flip force half-weights 4 and 6 in some order.
    # Generate rows without the lookup buckets used in the Lean proof.
    rows, initial, flags = set(), 0, 0
    by_class = {}
    for low_w in (4, 6):
        high_w = 10 - low_w
        lo, hi = support(10, low_w), support(9, high_w)
        initial += len(lo) * len(hi)
        for x_hi in hi:
            for x_lo in lo:
                x = (x_hi << 10) | x_lo
                if all(((x_lo ^ (m & 1023)).bit_count() & 2) ==
                       ((12 - (x_hi ^ (m >> 10)).bit_count()) & 2) for m in columns):
                    flags += 1
                # Weight-ten masks intersect a row in 4 or 6 positions exactly
                # when the translated weights are 12 or 8.
                is_row = all((x & m).bit_count() in (4, 6) for m in masks)
                require(is_row == valid(x, masks), 'translated-weight test')
                if is_row:
                    rows.add(x)
        by_class[str(low_w)] = len(lo) * len(hi)
    require((initial, flags, len(rows)) == (44100, 2760, 1120), 'recorded row counts')
    entries = [ent for i in range(21) for ent in table(source, 'part' + str(i))]
    require(all(x >> 10 == h for h, part in entries for x in part), 'high index')
    require([x for _, part in entries for x in part] == sorted(rows), 'row list equality')
    require(len({h for h, _ in entries}) == len(entries), 'unique high indices')
    return rows, dict(initial=initial, by_low_weight=by_class, flags=flags, high_indices=len(entries),
                      valid=len(rows), sorted_rows_sha256=digest(sorted(rows)))


def residue_hits(clique, rows):
    banks = []
    for k, mod in enumerate((4093, 4091, 4079)):
        bank = int(re.search(r'(?m)^private def bank' + str(k) + r' : ℕ := (0x[0-9a-f]+)$', clique)[1], 16)
        require(bank == sum(1 << r for r in {x % mod for x in rows}), 'bank ' + str(k))
        banks.append((mod, bank))
    # Test actual Lean bits for all possible XOR values of two normalized rows.
    hits = {x for x in range(LIMIT) if all((b >> (x % m)) & 1 for m, b in banks)}
    require(rows < hits and len(hits) == 8869, 'residue filter')
    return hits


def pair_join(anchors, rows, pair_ok):
    """Join two ordered, disjoint, compatible edges by complementary XOR buckets."""
    answers, detail = [], []
    for a in anchors:
        adjacent = sorted(x for x in rows if (a ^ x) in pair_ok)
        by_xor = defaultdict(list)
        for left, right in combinations(adjacent, 2):
            z = left ^ right
            if z in pair_ok:
                by_xor[z].append((left, right))
        before = len(answers)
        for z, pairs in by_xor.items():
            comps = by_xor.get(TOTAL ^ a ^ z, ())
            for b, c in pairs:
                for d, e in comps:
                    if c < d and all(t in pair_ok for t in (b ^ d, b ^ e, c ^ d, c ^ e)):
                        answers.append((a, b, c, d, e))
        detail.append(dict(anchor=a, adjacent=len(adjacent), compatible_edges=sum(map(len, by_xor.values())),
                           tuples=len(answers) - before))
    return sorted(answers), detail


def violations(t, anchors, masks, target=TOTAL):
    a, b, c, d, e = t
    tests = {
        'anchor': a in anchors,
        'tail_order': b < c < d < e,
        'total_xor': a ^ b ^ c ^ d ^ e == target,
        'individual': all(valid(x, masks) for x in t),
        'pairwise': all(valid(x ^ y, masks) for x, y in combinations(t, 2))
    }
    return [name for name, passed in tests.items() if not passed]


def stress(tuples, anchors, masks, rows, hits):
    out = {}
    a, b, c, d, e = tuples[0]
    for name, v, total, reason in [
        ('tail_transposition', (a, c, b, d, e), TOTAL, 'tail_order'),
        ('anchor_transposition', (b, a, c, d, e), TOTAL, 'anchor'),
        ('wrong_total', tuples[0], 1022, 'total_xor')
    ]:
        rejected = violations(v, anchors, masks, total)
        require(rejected == [reason], name)
        out[name] = dict(tuple=v, total=total, rejected_by=rejected)
    dup = tuples[:-1] + tuples[:1]
    require(len(dup) == 12 and len(set(dup)) == 11 and all(not violations(t, anchors, masks) for t in dup),
            'length alone')
    out['duplicate_instead_of_last'] = dict(length=len(dup), distinct=len(set(dup)), individually_valid=True)
    trim = tuples[:-1]
    require(len(trim) == len(set(trim)) == 11, 'Nodup alone')
    out['remove_last'] = dict(length=len(trim), distinct=len(set(trim)), omitted=tuples[-1])
    flipped = a ^ ((1 << 20) - 1)
    require(LIMIT <= flipped < (1 << 20) and flipped.bit_count() == 10
            and all((flipped ^ m).bit_count() in (8, 12) for m in [HIGH] + masks)
            and not valid(flipped, masks), 'high bit')
    out['top_bit'] = dict(x=flipped, passed_weights=True, passed_bound=False)
    hit = min(x for x in hits - rows if x.bit_count() == 10 and (x ^ HIGH).bit_count() in (8, 12))
    bad = next(m for m in masks if (hit ^ m).bit_count() not in (8, 12))
    require(not valid(hit, masks), 'false positive')
    out['residue_false_positive'] = dict(x=hit, mask=bad, bad_translated_weight=(hit ^ bad).bit_count())
    return out


def evaluate():
    defs, source, clique, exact = [read(name) for name in PIN]
    require('RowConstraints a b c d e ↔ (a,b,c,d,e) ∈ solutions' in exact and
            'solutions.length = 12 ∧ solutions.Nodup' in exact, 'target text')
    cols, masks = mask_data(defs)
    rows, counts = row_data(source, cols, masks)
    hits = residue_hits(clique, rows)
    anchors, table12 = table(defs, 'reps'), table(defs, 'solutions')
    require(len(set(anchors)) == len(anchors) == 14 and set(anchors) <= rows, 'representatives')
    require(len(table12) == len(set(table12)) == 12, 'length and no duplicates')
    require(all(not violations(t, anchors, masks) for t in table12), 'converse')
    expected = sorted(table12)
    joined, detail = pair_join(anchors, rows, rows)
    relaxed, r_detail = pair_join(anchors, rows, hits)
    require(joined == expected and relaxed == expected, 'no omissions, extras or multiplicities')
    return dict(method='fixed-weight halves and complementary pair buckets', sources=PIN, rows=counts,
                anchor_count=len(anchors), nonempty_anchors=sum(x['tuples'] > 0 for x in detail),
                exact_per_anchor=detail, relaxed_per_anchor=r_detail,
                hit_count=len(hits), excess_hits=len(hits - rows),
                solutions=joined, sorted_tuples_sha256=digest(joined),
                checked_distinct=len(set(joined)), direct_converse=len(table12),
                controls=stress(table12, anchors, masks, rows, hits))


if __name__ == '__main__':
    print(json.dumps(evaluate(), sort_keys=True, indent=2))

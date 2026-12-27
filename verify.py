"""Finite certificates from the source of aiXiv 2612.10246v3. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
import json
import re
import sys


SOURCE = "ed6061f2b6ad68c291e8e833c952fddf338825c6de60c86653b1aa77134729de"
ALLOWED = (8, 12, 16)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def article(path):
    data = Path(path).read_bytes()
    require(sha256(data).hexdigest() == SOURCE, "expected the unmodified v3 TeX source")
    # One-based line numbers throughout. No TeX is executed.
    return [""] + data.decode("utf-8").splitlines()


def numeric_table(lines, width, n):
    result = {}
    for line in lines:
        fields = line.rstrip("\\").strip().rstrip("&").split("&")
        require(len(fields) % width == 0, "table width")
        for i in range(0, len(fields), width):
            key, *row = map(int, fields[i:i + width])
            require(key not in result, "duplicate row")
            result[key] = row
    require(set(result) == set(range(1, n + 1)), "table keys")
    return result


def span(basis):
    words = [0]
    for b in basis:
        words += [x ^ b for x in words]
    return words


def pivot_positions(columns):
    seen = {0}
    for pos, v in enumerate(columns):
        if v not in seen:
            yield pos
            seen |= {x ^ v for x in seen}


def weight_list(columns, k):
    """List weights in message order, with the zero word first."""
    rows = [sum(((v >> bit) & 1) << j for j, v in enumerate(columns)) for bit in range(k)]
    return [x.bit_count() for x in span(rows)]


def character(x, y):
    return 1 - 2 * ((x & y).bit_count() % 2)


def heavy_rows(lines):
    triples = set()
    for line in lines[295:303]:
        m = re.fullmatch(r"(\d+)&(\d+)&\\texttt\{([0-9a-f ]+)\}\\\\", line)
        require(m is not None, "heavy row syntax")
        h, t = map(int, m.groups()[:2])
        rows = [int(v, 16) for v in m[3].split()]
        require(all(0 < v < (1 << 42) for v in rows), "42-bit row")
        require(rows[0].bit_count() == h, "heavy weight")
        for k in range(t + 1, len(rows) + 1):
            words = span(rows[:k])
            require(len(set(words)) == (1 << k), "independence")
            require(min(x.bit_count() for x in words[1:]) >= 20, "minimum distance")
            require([x for x in words if x.bit_count() >= 32] == [rows[0]], "heavy word")
            require({x for x in words if x.bit_count() == 28} == set(rows[1:t+1]), "28-layer")
            require((h, t, k) not in triples, "duplicate prefix")
            triples.add((h, t, k))
    expected = {(32, t, k) for t in range(1, 5) for k in range(t + 1, 7)}
    expected |= {(h, 1, k) for h, end in [(33, 5), (34, 5), (35, 4), (36, 6)]
                 for k in range(2, end + 1)}
    require(triples == expected, "heavy spectrum witnesses")
    require(len({(t, k) for h, t, k in triples}) == 14, "projected pairs")
    return sorted(triples)


def analytic_examples():
    # In (d,v) the d component is the low bit. Check both equality constructions.
    five = [(v << 1) | 1 for v in range(16) for _ in range(v.bit_count())]
    five += [v << 1 for v in range(16) if v.bit_count() >= 3 for _ in range(2)]
    w = weight_list(five, 5)
    require(len(five) == 42 and w == [
        ((0, 28, 20, 20, 24), (32, 20, 20, 20, 24))[x & 1][(x >> 1).bit_count()]
        for x in range(32)], "five-row construction")
    points = [(a*b ^ b*c ^ c*a) | ((a ^ b ^ c) << 1) | (a << 2) | (b << 3) | (c << 4)
              for a, b, c in product(range(2), repeat=3)]
    six = []
    for v, count in Counter(five).items():
        u, rem = divmod(-sum(character(v, y) for y in points), 4)
        n, odd = divmod(count + u, 2)
        require(not rem and not odd and 0 <= n <= count, "split feasibility")
        six += [v] * n + [v | 32] * (count - n)
    require(weight_list(six, 6) == w + [24 if x in points else 20 for x in range(32)],
            "six-row construction")
    return [sorted(Counter(weight_list(c, k)).items()) for c, k in [(five, 5), (six, 6)]]


def lift_table(lines):
    flats = {tuple(sorted(span(b))) for b in combinations(range(1, 64), 3)
             if b[0] ^ b[1] != b[2]}
    require(len(flats) == 1395, "three-space count")
    target = numeric_table(lines[638:646], 4, 15)
    quotient_invariants = set()
    transformed = []
    data = []
    for i, line in enumerate(lines[578:593], 1):
        label, digits = line.split(" ", 1)
        cols = bytes.fromhex(digits)
        require(int(label) == i and len(cols) == 48 and 0 not in cols, "lift row")
        mult = Counter(cols)
        require(Counter(mult.values()) == {1: 44, 2: 2}, "lift multiplicities")
        a, b = [v for v in mult if mult[v] == 2]
        pairs = [(x, y) for x, y in combinations([v for v in mult if mult[v] == 1], 2)
                 if x ^ y == a ^ b]
        require(len(pairs) == 1 and {a, b, *pairs[0]} == {1, 65, 129, 193}, "plane")
        # An affine symmetry must fix every uniquely coloured label.
        diffs = Counter(x ^ y for x, y in combinations(cols, 2))
        colours = {v: sum(diffs[v ^ x] ** 3 for x in cols) for v in mult}
        population = Counter(colours.values())
        anchors = [v for v in mult if population[colours[v]] == 1]
        require(len(list(pivot_positions([x ^ anchors[0] for x in anchors]))) == 8,
                "affine span of anchors")
        offset_count = 0
        for offset in set(range(256)) - mult.keys():
            w = weight_list([v ^ offset for v in cols], 8)
            require(Counter(w) == {0: 1, 20: 83, 24: 83, 28: 89}, "translated weights")
            offset_count += 1
        require(offset_count == 210, "full-support translations")
        projected = [(v & 63) ^ 1 for v in cols if (v & 63) != 1]
        q = Counter(projected)
        spectrum = weight_list(projected, 6)
        require(len(projected) == 42 and set(spectrum[1:]) <= {20, 24, 28}, "projection")
        j = sum(sum(q[x] for x in flat) == 6 for flat in flats)
        require(j not in quotient_invariants, "distinct J")
        quotient_invariants.add(j)
        t = spectrum.count(28)
        require(target[i] == [t, j, len(anchors)], "projection statistics")
        n = (0,) + tuple((w - 20) // 4 for w in spectrum[1:])
        require(weight_list(expand(n), 6)[1:] == [8 + 4 * q[v] for v in range(1, 64)],
                "inverse transform")
        require(n.count(2) == t == list(q.values()).count(2), "double counts")
        transformed.append(n)
        data.append([i, t, j, len(anchors), offset_count])
    require(Counter(row[1] for row in data) == {0: 2, 1: 2, 2: 3, 3: 4, 4: 2, 5: 1, 7: 1},
            "quotient histogram")
    return transformed, data


def expand(freq):
    return [v for v, n in enumerate(freq) for _ in range(n)]


def invariant(freq):
    """Keep at most one row per fingerprint. The mass check detects lost classes."""
    return tuple(sorted((n, tuple(sorted((m, freq[u ^ v]) for u, m in enumerate(freq))))
                        for v, n in enumerate(freq)))


def stabilizer(weights):
    # On messages, build invertible images of a basis, checking every newly
    # forced sum. Weight preservation recovers all multiplicities by inversion.
    d = len(weights)
    classes = {}
    for v in range(1, d):
        classes.setdefault(weights[v], []).append(v)
    order = sorted(range(1, d), key=lambda v: len(classes[weights[v]]))
    orig = span([order[i] for i in pivot_positions(order)])

    def extend(images):
        s = len(images)
        if s == d:
            return 1
        total = 0
        for a in classes[weights[orig[s]]]:
            if a not in images and all(weights[a ^ b] == weights[orig[i+s]]
                                       for i, b in enumerate(images)):
                total += extend(images + [a ^ b for b in images])
        return total

    return extend([0])


def split_rows(parent, k):
    # Last bit per label, for the step to rank k <= 4. Weight conditions
    # handle the whole new coset, so in particular exclude dependent rows.
    cap = 1 << (7-k)
    choices = [range(max(0, n-cap), min(n, cap)+1) for n in parent]
    if k == 4:
        choices[0] = [parent[0]]
    for high in product(*choices):
        if sum(high) not in ALLOWED:
            continue
        child = tuple(n-i for n, i in zip(parent, high)) + high
        if set(weight_list(expand(child), k)[1:]) <= set(ALLOWED):
            yield child, prod(comb(n, i) for n, i in zip(parent, high))


def last_rows(freq, k):
    # For the larger ranks, try every labelling with zero bits on the
    # pivots. Old-row additions act freely and give the factor 2^(k-1).
    cols = expand(freq)
    piv = list(pivot_positions(cols))
    require(len(piv) == k-1 and freq[0] == 0, "full-support parent")
    labels = [v for i, v in enumerate(cols) if i not in piv] + [cols[i] for i in piv]
    old = span([sum(((v >> b) & 1) << i for i, v in enumerate(labels))
                for b in range(k-1)])
    cap = 1 << (7-k)
    masks = [(sum(1 << i for i, u in enumerate(labels) if u == v), n)
             for v, n in enumerate(freq) if n > cap]
    total = 0
    for bits in range(1 << (21 - len(piv))):
        if bits.bit_count() not in ALLOWED:
            continue
        if any((bits ^ r).bit_count() not in ALLOWED for r in old[1:]):
            continue
        if all(n-cap <= (mask & bits).bit_count() <= cap for mask, n in masks):
            total += len(old)
    return total


def rank_five(lines):
    printed = {}
    for line in lines[851:878]:
        m = re.fullmatch(r"\\texttt\{([0-9A-V]{21})\} & (\d+) & (\d+) & (\d+)\\\\", line)
        require(m is not None, "rank-five syntax")
        cols = [int(x, 32) for x in m[1]]
        entry = list(map(int, m.groups()[1:]))
        require(cols == sorted(cols) and len(set(cols)) == entry[0], "rank-five support")
        freq = tuple(cols.count(x) for x in range(32))
        printed[freq] = entry
    require(len({invariant(f) for f in printed}) == 27, "rank-five fingerprints")
    return printed


def mass(lines, projections):
    expected = numeric_table(lines[802:808], 5, 6)
    fifth = rank_five(lines)
    sixth = numeric_table(lines[830:835], 3, 15)
    parents = {(21,): 1}
    totals, counts = [], []
    for k in range(1, 7):
        extended = 0
        if k <= 4:
            candidates = {}
            for parent, size in parents.items():
                for f, labelled in split_rows(parent, k):
                    extended += size * labelled
                    candidates.setdefault(invariant(f), f)
            rows = list(candidates.values())
        else:
            for f, size in parents.items():
                e = last_rows(f, k)
                if k == 6:
                    require(e == fifth[f][2], "rank-five extension")
                extended += size * e
            rows = list(fifth) if k == 5 else projections
        parents = {}
        deleted = Fraction(0)
        d = 1 << k
        group = prod(d - (1 << i) for i in range(k))
        layer = []
        for i, f in enumerate(rows, 1):
            require(len(f) == d and min(f) >= 0 and sum(f) == 21, "transformed length")
            require((k < 4 or not f[0]) and max(f) <= 1 << (7-k), "support and cap")
            w = weight_list(expand(f), k)
            require(set(w[1:]) <= set(ALLOWED), "transformed weights")
            s, g = d - f.count(0), stabilizer(w)
            require(g > 0, "stabilizer order")
            if k == 5:
                require([s, g] == fifth[f][:2], "rank-five stabilizer")
            if k == 6:
                require([s, g] == sixth[i], "rank-six stabilizer")
            size, rem = divmod(group * factorial(21), g * prod(map(factorial, f)))
            require(not rem and f not in parents, "orbit size")
            parents[f] = size
            fraction = 1 if k < 5 else Fraction(d - 1 - s, d - 1)
            require(fraction > 0, "positive deletion fraction")
            deleted += size * fraction
            layer.append([s, g])
        require(extended == deleted, "mass balance")
        result = [len(rows), extended, sum(parents.values()), int(deleted)]
        require(expected[k] == result, "printed mass totals")
        totals.append([k] + result)
        counts.append(layer)
    return {"mass_by_rank": totals, "rank_five_s_g_e": list(fifth.values()),
            "rank_six_s_g": counts[-1]}


def verify(path):
    lines = article(path)
    triples = heavy_rows(lines)
    examples = analytic_examples()
    projections, lifts = lift_table(lines)
    return {"sha256": SOURCE, "prefix_h_t_k": triples, "analytic_spectra": examples,
            "lift_t_J_anchors_translations": lifts, **mass(lines, projections)}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 -IB verify.py 2612.10246v3.tex")
    print(json.dumps(verify(sys.argv[1]), indent=2))

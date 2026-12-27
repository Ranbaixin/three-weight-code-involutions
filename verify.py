"""Finite calculations in aiXiv:2612.10197v2. Python 3.10+, no dependencies."""

import json
from collections import Counter
from itertools import combinations
from math import comb, prod
from pathlib import Path


BASE = Path(__file__).resolve().parent
V = range(256)
U = range(512)
PARITY = [x.bit_count() & 1 for x in U]
WEIGHTS = (20, 24, 28)
ORDERS = {1: 768, 2: 27648, 5: 8064, 6: 1536}


def check(condition, label):
    if not condition:
        raise ValueError(label)


def inputs():
    masks = [[int(x) for x in row.split()]
             for row in (BASE / "masks.txt").read_text(encoding="ascii").splitlines()]
    return masks, json.loads((BASE / "cases.json").read_bytes())


def transform(f):
    return [sum((-a if PARITY[u & x] else a) for x, a in enumerate(f)) for u in U]


def centered(x):
    # Interleaved coordinates X0,Y0,X1,Y1,X2,Y2 followed by t0,t1,t2.
    bit = int((x & 21) == 0) ^ int((x & 42) == 0)
    for i in range(3):
        bit ^= int((x & ((3 << (2*i)) | (64 << i))) == 0)
    return 2*bit - 1


def change(x):
    return x ^ (PARITY[x & 20] << 6) ^ (PARITY[x & 6] << 8) ^ 511


def sign_tests(masks, maps):
    check(len(masks) == 8 and len(maps) == 4, "table length")
    signs, spectra, translated = {}, {}, set()
    sizes = []
    for i, row in enumerate(masks, 1):
        check(len(row) == len(set(row)) and
              all(0 <= a < 512 and a.bit_count() <= 3 for a in row), "monomials")
        f = [(-1)**sum((x & a) == a for a in row) for x in U]
        check(f.count(1) == 164, "positive count")
        signs[i] = f
        w = spectra[i] = transform(f)
        check(0 not in w and w[0] == -184, "spectrum")
        if i > 1:
            check(w[[32, 2, 2, 1, 1, 1, 1][i-2]] == -104, "frequency test")
        sizes.append(sum(abs(a) == 8 for a in w))
        for t in U:
            translated.add(bytes(f[x ^ t] > 0 for x in U))
    check(len(translated) == 8*512, "distinct translates")
    check(sizes == [303, 343, 343, 343, 301, 323, 323, 323], "absolute counts")

    check([(i, j) for i, j, _, _ in maps] == [(3, 2), (4, 2), (7, 6), (8, 6)],
          "map indices")
    for i, j, cols, a in maps:
        check(len(cols) == 9 and all(type(x) is int and x in U for x in cols + [a]),
              "map shape")
        images = [0]
        for b in cols:
            images += [v ^ b for v in images]
        check(len(set(images)) == 512, "singular")
        for x in U:
            arg = sum(PARITY[b & (x ^ a)] << k for k, b in enumerate(cols))
            check(signs[i][arg] == signs[j][x], "affine identity")
            v = images[x]
            check(spectra[i][x] == (-1)**PARITY[v & a] * spectra[j][v], "Walsh identity")

    f = [centered(x) for x in U]
    check(f == [signs[1][change(x)] for x in U], "centering")
    w = transform(f)
    check(Counter(w) == {-184: 1, -56: 6, -24: 151, 8: 303, 40: 45, 72: 6},
          "centered spectrum")
    check([w[1 << i] for i in range(9)] == [72]*6 + [40]*3, "basis values")
    gl = prod(512 - (1 << j) for j in range(9))
    check(all(gl % order == 0 for order in ORDERS.values()), "division")
    total = 512*sum(gl // order for order in ORDERS.values())
    check(total == 756987922760787925401600, "orbit sum")
    return dict(absolute_eight=sizes, distinct_translates=len(translated),
                orders_used_in_sum=list(ORDERS.values()), orbit_sum=str(total))


def weights(cols):
    return [sum(PARITY[x & u] for x in cols) for u in V]


def labels(cols):
    check(len(cols) == 48 and all(type(x) is int and x in V for x in cols), "columns")
    return [cols.count(x) for x in V]


def collisions(freq):
    return sum(comb(c, 2) for c in freq)


def expected(p, z):
    return {0: 1, 20: 75+4*p+16*z, 24: 99-8*p, 28: 81+4*p-16*z}


def columns(cols, p):
    freq = labels(cols)
    check(freq[0] == 0 and collisions(freq) == p, "profile")
    w = weights(cols)
    check(Counter(w) == expected(p, 0), "all word weights")
    triples = Counter(x ^ y ^ z for x, y, z in combinations(cols, 3))
    quads = sum((a ^ b ^ c ^ d) == 0 for a, b, c, d in combinations(cols, 4))
    check(quads == 684 - 18*p, "dual fourth")
    for t in V:
        # Odd sets move by t. Even sets have unchanged sum.
        check(triples[t] == 70 - 13*freq[t], "dual third")
        check(Counter(weights([x ^ t for x in cols])) == expected(p, freq[t]),
              "translations")
    return freq, w, dict(p=p, frequencies=[w.count(i) for i in WEIGHTS],
                         dual=[triples[0], quads])


def is_plane(q):
    return (len(q) == 4 and len(set(q)) == 4 and all(type(x) is int and x in V for x in q)
            and q[0] ^ q[1] ^ q[2] ^ q[3] == 0)


def extension(freq, q, t):
    check(is_plane(q), "plane")
    check(sum(freq[x] for x in q) == 6, "plane mass")
    copies = {tuple(sorted(x ^ h for x in q)) for h in V}
    copies.remove(tuple(sorted(q)))
    hist = Counter(sum(freq[x] for x in coset) for coset in copies)
    check(len(copies) == 63 and max(hist) == (2 if t else 1), "parallel planes")
    check(hist[2] == t, "extensions")
    return [hist[j] for j in range(3)]


def replace(cols, plane, h):
    check(is_plane(plane) and all(x in cols for x in plane), "move source")
    check(h in V and plane[0] ^ h not in plane, "move direction")
    new = cols.copy()
    for x in plane:
        new.remove(x)
    return new + [x ^ h for x in plane]


def prescribed_moments(freq):
    d, c = freq.count(2), freq.count(3)
    p = collisions(freq)
    check(p == d + 3*c and d*c == 0 and c <= 1, "multiplicities")
    singles = Counter(a ^ b for a, b in combinations([x for x in V if freq[x] == 1], 2))
    e = sum(singles[a ^ b] for a, b in combinations([x for x in V if freq[x] == 2], 2))
    return [
        690880, 48*10795, 1128*127 + 10668*p,
        comb(48, 3) + 126*(46*p - 3*c) + 10794*c,
        684 - 18*p + 126*comb(d, 2) + 127*45*c + d*(1036-p) + 2970*c,
        44*comb(d, 2) + d*(46 - 2*p) + 1080*c,
        comb(d, 3) + e + 30*c,
    ]


def cosets():
    # For a two-dimensional direction, take the least two nonzero vectors.
    for a in range(1, 256):
        for b in range(a+1, 256):
            c = a ^ b
            if b < c:
                rows = [(x, x ^ a, x ^ b, x ^ c) for x in V
                        if x < x ^ a and x < x ^ b and x < x ^ c]
                check(len(rows) == 64, "cosets")
                yield rows


def census(cols, inputs_by_label, original):
    hist = {i: Counter() for i in cols}
    moves = {i: [0, 0] for i in original}
    # The weight increments for a move are the difference of two blocks.
    for rows in cosets():
        for name, (freq, w) in inputs_by_label.items():
            hist[name].update(freq[a] + freq[b] + freq[c] + freq[d] for a, b, c, d in rows)
            if name not in moves:
                continue
            for q in rows:
                if not all(freq[x] for x in q):
                    continue
                # A nonconstant functional sees two ones on every parallel
                # plane. Only functionals vanishing on the direction change.
                a, b, c, _ = q
                varying = [u for u in range(1, 256)
                           if not PARITY[u & (a ^ b)] and not PARITY[u & (a ^ c)]]
                check(len(varying) == 63, "annihilator")
                for target in rows:
                    if target == q:
                        continue
                    h = a ^ target[0]
                    moves[name][0] += 1
                    if any(PARITY[u & h] and
                           w[u] + (4 if not PARITY[u & a] else -4) not in WEIGHTS
                           for u in varying):
                        continue
                    new = replace(cols[name], q, h)
                    f = labels(new)
                    check(set(weights(new)[1:]) <= set(WEIGHTS), "moved weights")
                    check(collisions(f) <= 4 and sum(sorted(f)[-2:]) <= 4, "moved bounds")
                    moves[name][1] += 1
    check([sum(x) for x in zip(*moves.values())] == [143073, 365], "moves total")
    for name, h in hist.items():
        check(max(h) <= 6, "plane bound")
        mom = [sum(v*comb(k, j) for k, v in h.items()) for j in range(7)]
        check(mom == prescribed_moments(inputs_by_label[name][0]), "moments")
    same = [311139, 264906, 93715, 18780, 2217, 122, 1]
    distributions = {s: [h[i] for i in range(7)] for s, h in hist.items()}
    check(distributions["II"] == distributions["III"] == same, "histograms")
    return moves, distributions


def compute(masks, data):
    sign = sign_tests(masks, data["maps"])
    cols = dict(data["columns"])
    p_values = {"P": 0, "I": 4, "II": 2, "III": 2}
    check(cols.keys() == p_values.keys(), "matrix names")
    original = list(cols)
    check([t[3] for t in data["moves"]] == [1, 3], "examples")
    for name, q, shift, p in data["moves"]:
        cols[f"p={p}"] = replace(cols[name], q, shift)
        p_values[f"p={p}"] = p
    matrices, info = {}, {}
    for name, values in cols.items():
        f, w, summary = columns(values, p_values[name])
        matrices[name] = summary
        info[name] = (f, w)
    f = info["I"][0]
    check([f[1] + f[2], sum(f[:4]), sum(f[:8])] == [4, 6, 8], "nested flats")
    check(sorted(p[2] for p in data["planes"]) == [0, 1, 2, 3, 4, 5, 7], "extension rows")
    through = {str(t): extension(info[s][0], q, t) for s, q, t in data["planes"]}
    moves, distributions = census(cols, info, original)
    return dict(signs=sign, matrices=matrices, moves=moves, histogram=distributions,
                extensions_by_t=through)


if __name__ == "__main__":
    print(json.dumps(compute(*inputs()), indent=2, sort_keys=True))

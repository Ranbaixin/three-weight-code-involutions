"""Independent arithmetic, cyclic, incidence and covering checks for B19.

Use the standard library only. The cyclic argument enumerates generators.
The reduction from arbitrary subspaces to cyclic representatives is in Lean.
These counts are checks and do not supply any axiom or table to that proof.
"""

import collections
import json
import re
from functools import reduce
from itertools import combinations
from math import comb, factorial
from operator import xor
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ch = Path(__file__).with_name("profiles.txt").read_text(encoding="utf-8")


def coeff(n, u, k):
    return sum((-1) ** i * comb(u, i) * comb(n - u, k - i) for i in range(k + 1))


def poly(n, u, cs):
    return sum(c * coeff(n, u, i) for i, c in enumerate(cs))


for n in [13, 17, 18, 31]:
    for u in range(n + 1):
        if n == 13:
            assert poly(n, u, [13, 2, 2]) == (13 - 2 * u) ** 2 + 2 * (13 - 2 * u)
        if n == 17:
            assert poly(n, u, [45, 15, 15, 3, 3]) == 2 * (6 - u) * (8 - u) * (
                10 - u
            ) * (12 - u)
            assert poly(n, u, [66, 30, 9, 3]) == 4 * (8 - u) * (10 - u) * (12 - u)
        if n == 18:
            assert poly(n, u, [45, 0, 15, 0, 3]) == 2 * (6 - u) * (8 - u) * (10 - u) * (
                12 - u
            )
        if n == 31:
            assert poly(n, u, [15, 15, 3, 3]) == 4 * (12 - u) * (16 - u) * (20 - u)
print("13,17,18,31 Krawtchouk identities OK")
for n, dis in (
    (31, {0: 1, 12: 310, 16: 527, 20: 186}),
    (32, {0: 1, 12: 496, 16: 1054, 20: 496, 32: 1}),
):
    vals = [sum(a * coeff(n, i, k) for i, a in dis.items()) for k in range(n + 1)]
    assert all(v % sum(dis.values()) == 0 for v in vals)
    values = [a // sum(dis.values()) for a in vals]
    profile = json.loads(
        re.search(r"def profile" + str(n) + r" : List ℕ :=\s*(\[[\d,\s]+\])", ch)[1]
    )
    assert values == profile
    assert sum(values) == 2**21
    cs = [5, 5, 1, 1] if n == 31 else [40, 40, 10, 8, 1]
    assert [poly(n, i, cs) for i in dis] == [sum(dis.values()) * cs[0]] + [0] * (
        len(dis) - 1
    )
    if n == 32:
        assert [poly(n, i, [0, 5, 0, 1]) for i in dis] == [5120, 0, 0, 0, -5120]
    print("dual spectrum, packing identities OK", n, sum(values))


def mul(a, b):
    return reduce(xor, (a << i for i in range(b.bit_length()) if b >> i & 1), 0)


def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def span(rows):
    words = [0]
    for g in rows:
        words += [g ^ x for x in words]
    return words


def enumer(words):
    return dict(sorted(collections.Counter(x.bit_count() for x in words).items()))


def rotate(w, k):
    return sum(1 << ((k * i) % 31) for i in range(31) if w & (1 << i))


def syndromes(rows, n):
    cols = [sum(((r >> i) & 1) << j for j, r in enumerate(rows)) for i in range(n)]
    counts = [[1] + [0] * ((1 << len(rows)) - 1)]
    for i, s in enumerate(cols):
        counts.append([0] * len(counts[0]))
        for k in range(i + 1, 0, -1):
            prev = counts[k - 1]
            curr = counts[k]
            for c, a in enumerate(prev):
                curr[c ^ s] += a
    spectra = list(zip(*counts))
    d = n - 26
    t = d - 3
    assert list(spectra[0]) == json.loads(
        re.search(r"def profile" + str(n) + r" : List ℕ :=\s*(\[[\d,\s]+\])", ch)[1]
    )
    centre_spectra = collections.Counter(
        (next(i for i, c in enumerate(q) if c), next(c for c in q if c))
        for q in spectra
    )
    for q in spectra:
        if n == 31:
            assert q[3] + q[2] + 5 * q[1] + 5 * q[0] == 5
        if n == 32:
            assert q[4] + 8 * q[3] + 10 * q[2] + 40 * q[1] + 40 * q[0] == 40
    assert max(centre_spectra) == (n - 28, 5 if n == 31 else 40)
    stats = collections.Counter()
    for K in combinations(range(n), d):
        if not reduce(xor, (cols[i] for i in K)):
            stats.update(combinations(K, t))
    assert len(stats) == comb(n, t) and set(stats.values()) == {4}
    print(
        "independent dual coset leaders (min distance, multiplicity) and design incidences",
        n,
        dict(centre_spectra),
        len(stats),
    )


# Every binary cyclic code of dimension 10 has a monic generator of degree 21 dividing X^31+1.
# Multiplying the six distinct degree-five divisors and X+1 verifies the full factorization.
# Subdegrees 1,2 have no divisors of those six quintics, so all are irreducible.
factors = [x for x in range(33, 64, 2) if rem((1 << 31) ^ 1, x) == 0]
assert len(factors) == 6 and reduce(mul, factors, 3) == 1 + (1 << 31)
assert all(rem(x, p) for p in (2, 3, 7) for x in factors)
generators = [reduce(mul, S, 3) for S in combinations(factors, 4)]
assert len(set(generators)) == 15 and all(g.bit_length() == 22 for g in generators)
spectrum = {}
perms = {}
for g in generators:
    words = span([g << j for j in range(10)])
    spectrum[g] = enumer(words)
    perms[g] = {
        next(h for h in generators if rem(rotate(g, k), h) == 0) for k in range(1, 31)
    }
assert collections.Counter(min(x for x in P if x) for P in spectrum.values()) == {
    10: 3,
    12: 12,
}
print("generators by class under coordinate multipliers (full equivalence uses Lean)")
for orbit in sorted({tuple(sorted(S)) for S in perms.values()}):
    print(len(orbit), [format(v, "022b") for v in orbit], spectrum[orbit[0]])
    assert all(perms[g] == set(orbit) for g in orbit)
    if len(orbit) == 6:
        assert all(spectrum[g] == {0: 1, 12: 310, 16: 527, 20: 186} for g in orbit)
        rows = [orbit[0] << j for j in range(10)]
        assert enumer(span(rows + [(1 << 32) - 1])) == {
            0: 1,
            12: 496,
            16: 1054,
            20: 496,
            32: 1,
        }
        assert enumer([x ^ ((1 << 31) - 1) for x in span(rows)]) == {
            11: 186,
            15: 527,
            19: 310,
            31: 1,
        }
        for n, r in [(31, rows), (32, rows + [(1 << 32) - 1])]:
            syndromes(r, n)
assert len({tuple(sorted(S)) for S in perms.values()}) == 3
for p, dist in [
    ("1100010101110101001101", 12),
    ("1111110000100101011001", 12),
    ("1000111010000101110001", 10),
]:
    g = int(p, 2)
    assert min(x for x in spectrum[g] if x) == dist
print("Baicheva table 4.1.1 rows 64-66 OK")
assert (
    len(
        {
            tuple(sorted(perms[int(p, 2)]))
            for p in [
                "1100010101110101001101",
                "1111110000100101011001",
                "1000111010000101110001",
            ]
        }
    )
    == 3
)
print(
    "labelled count per class and total conditional on 155 and 2",
    factorial(31) // 155,
    2 * factorial(31) // 155,
)


def fourpoint(rows):
    blocks = [i for i in span(rows) if i.bit_count() == 12]
    f = collections.Counter()
    for block in blocks:
        f.update(
            sum(1 << i for i in T)
            for T in combinations([i for i in range(31) if block >> i & 1], 4)
        )
    assert len(f) == comb(31, 4)
    return f


def refine(P, rows):
    # A coordinate automorphism fixing 0 and mapping 1 to j respects all these colours.
    # Its restriction is uniquely determined if the colours on the source pair (0,1) are discrete.
    colors = {(j, i): 0 for j in range(1, 31) for i in range(1, 31) if j != i}
    for iteration in range(1, 16):
        palette = {}
        tmp = {}
        for (j, i), old_color in colors.items():
            base = 1 | (1 << j) | (1 << i)
            x = (
                old_color,
                tuple(
                    sorted(
                        (P[base | 1 << k], colors[j, k])
                        for k in range(1, 31)
                        if k not in (i, j)
                    )
                ),
            )
            tmp[j, i] = palette.setdefault(x, len(palette))
        colors = tmp
        if len({colors[1, i] for i in range(2, 31)}) == 29:
            break
    else:
        raise AssertionError("insufficient refinement")
    possible = [
        j
        for j in range(1, 31)
        if {colors[j, i] for i in range(1, 31) if i != j}
        == {colors[1, i] for i in range(2, 31)}
    ]
    valid = []
    for j in possible:
        im = {colors[j, i]: i for i in range(1, 31) if i != j}
        perm = [0, j] + [im[colors[1, i]] for i in range(2, 31)]
        assert len(set(perm)) == 31
        target = set(span(rows))
        if all(
            sum(1 << perm[i] for i in range(31) if r >> i & 1) in target for r in rows
        ):
            valid.append(j)
            assert perm == [(j * i) % 31 for i in range(31)]
    assert valid == [1, 2, 4, 8, 16]
    # All transformations fixing zero and preserving this code found. Translation is cyclic.
    return possible, iteration, valid, 31 * len(valid)


for k in ("1100010101110101001101", "1111110000100101011001"):
    g = int(k, 2)
    rows = [g << j for j in range(10)]
    P = fourpoint(rows)
    print(
        "weight 12 blocks, four-coordinate through count histogram",
        k,
        sorted(collections.Counter(P.values()).items()),
    )
    print(
        "refinement candidates, rounds, valid images for 1 fixing zero, group order",
        refine(P, rows),
    )


# The length-31 cyclic code is the kernel of reduction modulo g.
# The bit indexed by s records attainability of syndrome s at bounded weight.
def cover(g):
    n = 1 << 21
    universe = (1 << n) - 1
    masks = []
    for j in range(21):
        shift = 1 << j
        if j < 12:
            block = (1 << shift) - 1
            mask = universe // ((1 << (2 * shift)) - 1) * block
        else:
            mask = sum(((1 << shift) - 1) << x for x in range(0, n, 2 * shift))
        masks.append(mask)
    flips = [[1 << j for j in range(21) if rem(1 << i, g) >> j & 1] for i in range(31)]
    x = 1
    layers = [1]
    for level in range(1, 12):
        new = x
        for seq in flips:
            y = x
            for k in seq:
                lo = masks[k.bit_length() - 1]
                y = ((y & lo) << k) | ((y >> k) & lo)
            new |= y
        layers.append((new ^ x).bit_count())
        if level == 11:
            assert new == universe and (new ^ x) == 1 << rem((1 << 31) - 1, g)
        x = new
    assert layers[-1] == 1 and sum(layers) == n
    return tuple(layers)


for k in ("1100010101110101001101", "1111110000100101011001"):
    layers = cover(int(k, 2))
    assert (
        layers[7:10:2]
        == {
            "1100010101110101001101": (863226, 10912),
            "1111110000100101011001": (863474, 10664),
        }[k]
    )
    print("primal syndrome distance counts", k, layers)

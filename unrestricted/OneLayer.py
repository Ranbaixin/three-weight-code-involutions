"""Reject each passing prefix using only one more high label (3, 5 or 6).
All counts are ordinary integers. Repeated columns in the extra layer
are permitted in the test. No use of the binary linear solver or joint.jsonl.
"""

from collections import Counter
from itertools import combinations, permutations, product
from GridCheck import TABLE, anchors, canonical, char, drop, lift, lifts, walsh
from GridJoin import join, shape, signature


def images(i, h, rows):
    # Invert the transform on the four-dimensional plane z_i=0.
    domains = [sorted({r[h] for r in rows[lift(i, a, 0)]}) for a in range(16)]
    for w in product(*domains):
        if sum(w) % 16:
            continue
        counts = []
        for x in range(16):
            u = sum(v * char(a, x) for a, v in enumerate(w))
            if u < 0 or u % 16:
                break
            counts.append(u // 16)
        else:
            yield counts


def fibres(i, j, k, counts):
    # Multiplicities are labelled, even when copies give identical matchings.
    result = [[] for _ in range(4)]
    for t, n in enumerate(counts):
        x = lift(i, t, 0)
        result[x >> (2 * k) & 3].extend([x & (3 << (2 * j))] * n)
    return result


def cost(rows, h, i, j):
    k = 3 - i - j
    visits = 0
    allowed = [{r[h] for r in row} for row in rows]
    for a, b in product(images(i, h, rows), images(j, h, rows)):
        left = fibres(i, j, k, a)
        right = fibres(j, i, k, b)
        if list(map(len, left)) != list(map(len, right)):
            continue
        for choices in product(*(permutations(v) for v in right)):
            visits += 1
            s = tuple(
                (t << (2 * k)) | x | y
                for t in range(4)
                for x, y in zip(left[t], choices[t])
            )
            if all(walsh(s, z) in allowed[z] for z in range(64)):
                return None
    return visits


def eliminate(rows):
    best = None
    for h, (i, j) in enumerate(combinations(range(3), 2)):
        n = cost(rows, h, i, j)
        if n == 0:
            return 0
        if n is not None:
            best = n if best is None else min(best, n)
    if best is None:
        raise ValueError("no individual label excluded")
    return best


def run(n):
    passed, reps = Counter(), Counter()
    for a, stab in anchors(n):
        first = [walsh(a, z) for z in range(64)]
        allowed = [
            {key[1:] for key in TABLE[z] if key[0] == first[z]} for z in range(1, 64)
        ]
        pools = [
            list(lifts(i, a, [{w[i] for w in b} for b in allowed])) for i in range(3)
        ]
        for abc in join(pools, lambda i, v: signature(i, shape(i, v[0]))):
            sets, weights = zip(*abc)
            vals = list(zip(*weights))
            if not all(t in d for t, d in zip(vals, allowed)):
                continue
            rows = [[(6, 6, 6, 10) if n == 2 else (8, 8, 8, 8)]] + [
                TABLE[z][(first[z],) + v] for z, v in enumerate(vals, 1)
            ]
            m = eliminate(rows)
            passed[m] += 1
            if canonical(sets, stab):
                reps[m] += 1
    print(
        n,
        "all",
        sorted(passed.items()),
        "representatives",
        sorted(reps.items()),
        flush=True,
    )
    return passed, reps


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("assertions must be enabled")
    a, b = run(2)
    c, d = run(4)
    if (sum(a.values()), sum(b.values()), sum(c.values()), sum(d.values())) != (
        756,
        198,
        195,
        105,
    ):
        raise ValueError("unexpected prefix count")
    if b + d != Counter({0: 277, 4: 9, 6: 1, 24: 14, 36: 2}):
        raise ValueError("unexpected pairing costs")
    print("all 951 rejected before last canonicalization")

"""Independent normalized prefix generator and joint obstruction checker."""

import itertools
from functools import reduce
from operator import xor
from collections import defaultdict
from hashlib import sha256

ANF = (
    3,
    5,
    10,
    12,
    17,
    20,
    21,
    34,
    40,
    42,
    48,
    64,
    65,
    66,
    67,
    128,
    132,
    136,
    140,
    256,
    272,
    288,
    304,
)


def sign(n):
    return (-1) ** sum((n & m) == m for m in ANF)


def char(z, x):
    return 1 - 2 * ((x & z).bit_count() % 2)


def walsh(s, z):
    return sum(char(z, x) for x in s)


def mask(s):
    return sum(1 << x for x in s)


def lift(i, p, a):
    k = 2 * i
    d = (1 << k) - 1
    return (p & d) | (a << k) | ((p & ~d) << 2)


def drop(i, x):
    k = 2 * i
    return x & ((1 << k) - 1) | ((x >> (k + 2)) << k)


def perms():
    for pi in itertools.permutations(range(3)):
        for swap in range(2):
            f = tuple(
                sum(
                    ((n >> (2 * i + j)) & 1) << (2 * pi[i] + (j ^ swap))
                    for i in range(3)
                    for j in range(2)
                )
                for n in range(64)
            )
            for n in range(512):
                assert sign(n) == sign(
                    f[n & 63]
                    | sum(((n >> (6 + j)) & 1) << (6 + pi[j]) for j in range(3))
                )
            yield pi, f


GROUP = list(perms())


def tables(p, q):
    # Differences M(i,j)-M(i,0)-M(0,j)+M(0,0).
    for r in itertools.product(range(9), repeat=4):
        if sum(r) > 8:
            continue
        cols = [
            [ri + p * (i & j & 1) + q * ((i & j) >> 1) for i, ri in enumerate(r)]
            for j in range(4)
        ]
        for j in range(1, 4):
            lo = min(cols[j])
            cols[j] = [x - lo for x in cols[j]]
        extra = 8 - sum(map(sum, cols))
        if extra < 0 or extra % 4:
            continue
        for c1 in range(extra // 4 + 1):
            for c2 in range(extra // 4 + 1 - c1):
                c = [0, c1, c2, extra // 4 - c1 - c2]
                yield tuple(x + c[j] for j, col in enumerate(cols) for x in col)


GRIDS = {k: list(tables(*k)) for k in itertools.product(range(-2, 3), repeat=2)}
assert sum(map(len, GRIDS.values())) == 136


def support(z):
    idx = [t for t in range(8) if sign(z + 64 * t) < 0]
    out = defaultdict(set)
    for pm in itertools.product((1, -1), repeat=len(idx)):
        vals = tuple(
            sum(s * char(b, t) for s, t in zip(pm, idx))
            for b in (0, 1, 2, 4, 3, 5, 6, 7)
        )
        out[vals[:4]].add(vals[4:])
    return out


TABLE = [None] + [support(z) for z in range(1, 64)]


def valid(s):
    return (
        not walsh(s, 21)
        and not walsh(s, 42)
        and all((x ^ y).bit_count() > 1 for x, y in itertools.combinations(s, 2))
    )


def anchors(n):
    for xs in itertools.combinations(range(1, 64), n - 1):
        a = (0,) + xs
        if not valid(a):
            continue
        m = mask(a)
        stab = []
        for pi, f in GROUP:
            for off in a:
                h = mask(f[x ^ off] for x in a)
                if h < m:
                    break
                if h == m:
                    stab.append((pi, f, off))
            else:
                continue
            break
        else:
            yield a, stab


def shrink(i, s):
    return min(mask(x ^ (u << (2 * i)) for x in s) for u in range(4))


def lifts(i, a, allowed):
    p = walsh(a, lift(i, 5, 0)) // 2
    q = walsh(a, lift(i, 10, 0)) // 2
    x0 = reduce(xor, a)
    for d in GRIDS[p, q]:
        counts = list(d)
        for x in a:
            counts[drop(i, x)] -= 1
        if min(counts) < 0:
            continue
        opts = [
            list(itertools.combinations([lift(i, v, j) for j in range(4)], m))
            for v, m in enumerate(counts)
            if m
        ]
        for groups in itertools.product(*opts):
            s = sum(groups, ())
            if reduce(xor, s) != x0 or not valid(s) or mask(s) != shrink(i, s):
                continue
            w = tuple(walsh(s, z) for z in range(1, 64))
            if all(v in h for v, h in zip(w, allowed)):
                yield s, w


def canonical(s, stab):
    base = tuple(map(mask, s))
    for pi, f, off in stab:
        cand = [0] * 3
        for i, b in enumerate(s):
            j = pi[i]
            cand[j] = shrink(j, [f[x ^ off] for x in b])
        if tuple(cand) < base:
            return False
    return True


def solve(n):
    count, tests, passed = 0, 0, 0
    results = {}
    for a, stab in anchors(n):
        count += 1
        allowed = [
            {key[1:] for key in TABLE[z] if key[0] == walsh(a, z)} for z in range(1, 64)
        ]
        pools = [
            list(lifts(i, a, [{w[i] for w in b} for b in allowed])) for i in range(3)
        ]
        if not all(pools):
            continue
        for (s, m), (t, f), (u, g) in itertools.product(*pools):
            tests += 1
            pairs = list(zip(m, f, g))
            if not all(w in b for w, b in zip(pairs, allowed)):
                continue
            passed += 1
            if not canonical((s, t, u), stab):
                continue
            key = tuple(map(mask, (a, s, t, u)))
            assert key not in results
            results[key] = [[(6, 6, 6, 10) if n == 2 else (8, 8, 8, 8)]] + [
                sorted(TABLE[z][(walsh(a, z),) + w]) for z, w in enumerate(pairs, 1)
            ]
    print(
        n,
        "anchors",
        count,
        "checked",
        tests,
        "pass",
        passed,
        "canonical",
        len(results),
        flush=True,
    )
    return results


FACES = [m for m in range(64) if m.bit_count() <= 2]


def check(node, domain):
    if not isinstance(node, list):
        raise ValueError("bad node")
    if len(node) == 2:
        z, children = node
        if (
            type(z) != int
            or not 0 < z < 64
            or len(domain[z]) < 2
            or len(children) != len(domain[z])
        ):
            raise ValueError("incomplete row split")
        items = domain[z]
        result = 0
        for r, c in zip(items, children):
            d = domain[:]
            d[z] = [r]
            result += check(c, d)
        return result
    if len(node) != 4 or any(type(v) != int or not 0 <= v < (1 << 22) for v in node):
        raise ValueError("bad obstruction")
    score = [0] * 64
    # Expand the actual selected faces, independently of the GF(2) solver.
    for j, w in enumerate(node):
        for i, m in enumerate(FACES):
            if w >> i & 1:
                for z in range(64):
                    if z & m == m:
                        score[z] += domain[z][0][j]
    if sum(score) % 16 == 0:
        raise ValueError("no contradiction")
    for z, d in enumerate(domain):
        weights = [
            sum((w >> i) & 1 for i, m in enumerate(FACES) if z & m == m) for w in node
        ]
        if any((sum(a * b for a, b in zip(weights, r)) - score[z]) % 16 for r in d):
            raise ValueError("nonconstant residue")
    return 1


def verify(rows, expected):
    seen = set()
    total = 0
    for k, cert in rows:
        key = tuple(k)
        if key not in expected or key in seen:
            raise ValueError("unknown or duplicate prefix")
        seen.add(key)
        total += check(cert, expected[key])
    if len(seen) != len(expected):
        raise ValueError("missing prefix")
    return total


if __name__ == "__main__":
    import json
    from pathlib import Path

    if not __debug__:
        raise ValueError("assertions must be enabled")
    r = {**solve(2), **solve(4)}
    p = Path("joint.jsonl")
    items = [json.loads(l) for l in p.read_text().splitlines()]
    leaves = verify(items, r)
    print(
        "exact prefix comparison",
        len(r),
        "verified leaves",
        leaves,
        sha256(p.read_bytes()).hexdigest(),
    )
    broken = [(items[0][0], [0, 0, 0, 0])] + items[1:]
    for example, reason in (
        (broken, "no contradiction"),
        (items[:-1], "missing prefix"),
        (items[:1] + items, "unknown or duplicate prefix"),
    ):
        try:
            verify(example, r)
        except ValueError as err:
            if str(err) != reason:
                raise
            print("rejected", reason)
        else:
            raise ValueError("control accepted")

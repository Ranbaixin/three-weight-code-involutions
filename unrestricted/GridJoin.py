"""Compare the projection and prefix joins after the shared-margin lemma."""

import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path
from GridCheck import (
    anchors,
    TABLE,
    GRIDS,
    walsh,
    lifts,
    canonical,
    drop,
    lift,
    mask,
    check,
)


def margins(i, d):
    a, b = [k for k in range(3) if k != i]
    return {
        a: tuple(sum(d[j::4]) for j in range(4)),
        b: tuple(sum(d[4 * j : 4 * j + 4]) for j in range(4)),
    }


def signature(i, d):
    # Orient each opposite pair once. Comparing the two signatures tests equality.
    return tuple(m if i < 3 - i - k else m[::-1] for k, m in margins(i, d).items())


def join(pools, key):
    # Keys for i=0,1,2 have shared coordinates (1,2), (0,2), (0,1).
    groups = [defaultdict(list) for _ in pools]
    for i, v in enumerate(pools):
        for el in v:
            groups[i][key(i, el)].append(el)
    for (y, z), a in groups[0].items():
        for (x, z1), b in groups[1].items():
            if z == z1 and (x, y) in groups[2]:
                yield from itertools.product(a, b, groups[2][x, y])


def residual(i, a):
    p = walsh(a, lift(i, 5, 0)) // 2
    q = walsh(a, lift(i, 10, 0)) // 2
    for t in GRIDS[p, q]:
        c = list(t)
        for v in a:
            c[drop(i, v)] -= 1
        if min(c) >= 0:
            yield tuple(c)


def shape(i, s):
    f = Counter(drop(i, x) for x in s)
    return tuple(f[j] for j in range(16))


def tally(n, tickets):
    stats = Counter()
    for a, stab in anchors(n):
        stats["anchors"] += 1
        ds = [list(residual(i, a)) for i in range(3)]
        stats["table_product"] += len(ds[0]) * len(ds[1]) * len(ds[2])
        joined = list(join(ds, signature))
        stats["table_join"] += len(joined)
        keep = [set(v) for v in zip(*joined)] if joined else [set(), set(), set()]
        allowed = [
            {key[1:] for key in TABLE[z] if key[0] == walsh(a, z)} for z in range(1, 64)
        ]
        sets = [
            list(lifts(i, a, [{w[i] for w in b} for b in allowed])) for i in range(3)
        ]
        stats["layer_product"] += len(sets[0]) * len(sets[1]) * len(sets[2])
        for i in range(3):
            sets[i] = [
                (s, w, shape(i, s)) for s, w in sets[i] if shape(i, s) in keep[i]
            ]
        stats["after_table_filter"] += len(sets[0]) * len(sets[1]) * len(sets[2])
        for abc in join(sets, lambda i, el: signature(i, el[2])):
            stats["layer_join"] += 1
            pts, weights, _ = zip(*abc)
            triples = list(zip(*weights))
            if not all(t in b for t, b in zip(triples, allowed)):
                continue
            stats["pass"] += 1
            if not canonical(pts, stab):
                continue
            stats["canonical"] += 1
            k = tuple(map(mask, (a, *pts)))
            domain = [[(6, 6, 6, 10) if n == 2 else (8, 8, 8, 8)]] + [
                sorted(TABLE[z][(walsh(a, z),) + t]) for z, t in enumerate(triples, 1)
            ]
            stats["leaves"] += check(tickets.pop(k), domain)
    print(n, dict(stats), flush=True)
    return stats


if __name__ == "__main__":
    data = [json.loads(l) for l in Path("joint.jsonl").read_text().splitlines()]
    tickets = {tuple(k): v for k, v in data}
    if len(data) != len(tickets):
        raise ValueError("duplicate")
    stats = tally(2, tickets) + tally(4, tickets)
    if tickets or stats["leaves"] != 342 or stats["canonical"] != 303:
        raise ValueError("incomplete coverage")
    print("all certificates consumed once")

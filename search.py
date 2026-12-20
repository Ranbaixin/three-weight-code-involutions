"""Exhaust the two GF(4) projections for 16 coordinate triples. See README.md."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json

# 0, 1, w, w+1 with w^2 = w+1. Addition is XOR.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)


def normalize(v):
    scale = INV[next(filter(bool, v), 0)]
    return tuple(MUL[scale][x] for x in v)


def combine(coefficients, vectors):
    result = [0] * len(vectors[0])
    for a, row in zip(coefficients, vectors, strict=True):
        for j, x in enumerate(row):
            result[j] ^= MUL[a][x]
    return tuple(result)


def bits(values):
    return sum(1 << i for i in values)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def geometry(d):
    """Projective points, then the zero column. Each mask indexes hyperplanes."""
    points = [p for p in product(range(4), repeat=d) if next(filter(bool, p), None) == 1]
    points.sort(key=lambda p: (sum(map(bool, p)), p[::-1]))
    points.append((0,) * d)
    through = [bits(i for i, h in enumerate(points[:-1])
                    if combine(p, [(x,) for x in h]) == (0,)) for p in points]
    return points, through


# Fixed subcode dimension 1. The two multisets A,B have size eight each.
def normalized_halves(points, through):
    """Fix a basis and an extra point of maximum support among the four extras."""
    widths = [sum(map(bool, p)) for p in points]
    for size in range(5):
        fifth = points.index((1,) * size + (0,) * (4 - size))
        start = (0, 1, 2, 3, fifth)
        planes = [sum(through[i] >> j & 1 for i in start) for j in range(85)]
        if max(planes) > 4:
            continue
        # A plane meeting the start in t positions can absorb at most 4-t more.
        two, three, four = [bits(j for j, n in enumerate(planes) if n >= t)
                            for t in (2, 3, 4)]
        pool = [i for i, w in enumerate(widths) if w <= size]
        for tail in combinations_with_replacement(pool, 3):
            x, y, z = (through[i] for i in tail)
            if (four & (x | y | z) or three & ((x & y) | (x & z) | (y & z))
                    or two & x & y & z):
                continue
            yield start + tail


def changes_of_basis(half, points):
    """All normalized images, including choices with a repeated point."""
    index = {p: i for i, p in enumerate(points)}
    for basis in combinations(sorted(set(half)), 4):
        rows = [points[i] for i in basis]
        coords = {index[normalize(combine(p, rows))]: p for p in points}
        if len(coords) != len(points):
            continue
        extras = [coords[i] for i in (Counter(half) - Counter(basis)).elements()]
        size = max(sum(map(bool, p)) for p in extras)
        for j, pivot in enumerate(extras):
            if sum(map(bool, pivot)) != size:
                continue
            for order in permutations(range(4)):
                if any(pivot[i] == 0 for i in order[:size]):
                    continue
                for free in product((1, 2, 3), repeat=4 - size):
                    scale = tuple(INV[pivot[i]] for i in order[:size]) + free

                    def image(p):
                        v = tuple(MUL[a][p[i]] for a, i in zip(scale, order))
                        return index[normalize(v)]

                    tail = sorted(image(p) for k, p in enumerate(extras) if k != j)
                    yield (0, 1, 2, 3, image(pivot), *tail)


def blocks(through, forced):
    """Four occurrences meeting each of two distinguished planes exactly once."""
    p = forced & -forced
    q = (forced ^ p) & -(forced ^ p)
    if not q:
        raise ValueError("the two-plane split does not apply")
    parts = defaultdict(list)
    for i, v in enumerate(through):
        parts[v & (p | q)].append(i)
    for i in parts[p | q]:
        for tail in combinations_with_replacement(parts[0], 3):
            yield (i, *tail)
    for i, j in product(parts[p], parts[q]):
        for tail in combinations_with_replacement(parts[0], 2):
            yield (i, j, *tail)


def complements(through, counts):
    """Join two blocks by parity on all planes and exact totals on forced planes."""
    forced = bits(i for i, n in enumerate(counts) if n in (0, 4))
    parity = bits(i for i, n in enumerate(counts) if n % 2)
    seen = defaultdict(list)
    candidates = set()
    for block in blocks(through, forced):
        x, y, z, w = (through[i] for i in block)
        u, v = x | y, z | w
        a, b = x & y, z & w
        if forced & ((u & b) | (a & v)):  # three or more
            continue
        odd = x ^ y ^ z ^ w
        one = (u | v) & forced
        two = (a | b | (u & v)) & forced
        seen[odd, one, two].append(block)  # self-pairing is allowed
        for other in seen.get((parity ^ odd, forced ^ two, forced ^ one), ()):
            candidates.add(tuple(sorted(block + other)))
    return candidates


def fixed_one():
    points, through = geometry(4)
    remaining = set(normalized_halves(points, through))
    rows = []
    while remaining:
        a = min(remaining)
        orbit = set(changes_of_basis(a, points))
        if a not in orbit or not orbit <= remaining:
            raise ValueError("inconsistent change of basis")
        remaining -= orbit
        counts = [sum(through[i] >> j & 1 for i in a) for j in range(85)]
        candidates = complements(through, counts)
        for b in candidates:
            for j, x in enumerate(counts):
                y = sum(through[i] >> j & 1 for i in b)
                if x + y not in (2, 4, 6) or abs(x - y) > 2:
                    break
            else:
                raise ValueError(f"surviving halves {a}, {b}")
        rows.append({"A": list(a), "forms": len(orbit), "candidates": len(candidates)})
    return {"normalized": sum(r["forms"] for r in rows), "representatives": len(rows),
            "candidates": sum(r["candidates"] for r in rows), "survivors": 0, "rows": rows}


# Fixed subcode dimension 3. Group the 16 occurrences into eight labeled pairs.
def parity_supports(through):
    """Enumerate the binary kernel of the point-to-line incidence map."""
    pivots = {}
    kernel = [0]
    for i, column in enumerate(through):
        word = 1 << i
        while column:
            j = column.bit_length()
            if j not in pivots:
                pivots[j] = column, word
                break
            col, row = pivots[j]
            column ^= col
            word ^= row
        else:
            kernel += [v ^ word for v in kernel]
    return {s for s in kernel if s.bit_count() <= 16}


def support_orbits(points, through):
    # Only coverage matters. Every generator is an explicit invertible map.
    actions = [[points.index(normalize(f(*p))) for p in points] for f in (
        lambda a, b, c: (a, c, b), lambda a, b, c: (b, a, c),
        lambda a, b, c: (MUL[2][a], b, c), lambda a, b, c: (a ^ b, b, c))]
    remaining = parity_supports(through)
    while remaining:
        s = min(remaining)
        queue, seen = [s], {s}
        for t in queue:
            for action in actions:
                u = bits(action[i] for i in indices(t))
                if u not in seen:
                    seen.add(u)
                    queue.append(u)
        if not seen <= remaining:
            raise ValueError("parity support orbit is inconsistent")
        remaining -= seen
        yield s, len(seen)


def pairings(counts, through, free):
    """A line can contain at most one entire pair, and none if its sum is four."""
    if not counts:
        yield ()
        return
    i = max(counts, key=counts.get)
    n = counts[i]
    if (through[i] & free).bit_count() < n:
        return
    # A loop (i,i) uses every line through i, so it is only possible at n=2.
    choices = combinations([j for j in counts if i != j], n)
    for neighbors in choices:
        unused = free
        for j in neighbors:
            common = through[i] & through[j]
            if common & unused != common:
                break
            unused ^= common
        else:
            rest = {j: v - (j in neighbors) for j, v in counts.items()
                    if j != i and v > (j in neighbors)}
            for tail in pairings(rest, through, unused):
                yield tuple((i, j) for j in neighbors) + tail
    if n == 2 and through[i] & free == through[i]:
        rest = {j: v for j, v in counts.items() if j != i}
        for tail in pairings(rest, through, free ^ through[i]):
            yield ((i, i),) + tail


def bisections():
    # Any three different labels can be sent to 0,1,2 by an affine transformation.
    return sorted({tuple(sorted(bits(i for i, x in enumerate((0, 1, 2, *tail))
                                     if (x & u).bit_count() % 2) for u in range(1, 8)))
                   for tail in permutations(range(3, 8))})


def fixed_three():
    points, through = geometry(3)
    lines = [l | (1 << 21) for l in through[:-1]]  # zero belongs to every line
    splits = bisections()

    @cache
    def admissible(h):
        total = sum(h)
        return bits(i for i, group in enumerate(splits)
                    if all(abs(total - 2 * sum(h[j] for j in indices(m))) <= 2 for m in group))

    rows = []
    for s, orbit in support_orbits(points, through):
        multisets = matched = 0
        for extra in combinations(range(22), (16 - s.bit_count()) // 2):
            t = bits(extra)
            hits = []
            for l in lines:
                n = (s & l).bit_count() + 2 * (t & l).bit_count()
                if n not in (2, 4, 6):
                    break
                hits.append(n)
            if len(hits) != len(lines):
                continue
            multisets += 1
            counts = {i: (s >> i & 1) + 2 * (t >> i & 1) for i in indices(s | t)}
            free = bits(i for i, n in enumerate(hits) if n != 4)
            for pairs in pairings(counts, through, free):
                matched += 1
                possible = (1 << len(splits)) - 1
                for l in lines:
                    h = tuple((l >> i & 1) + (l >> j & 1) for i, j in pairs)
                    possible &= admissible(h)
                    if not possible:
                        break
                if possible:
                    raise ValueError(f"surviving pairs {pairs}, bisections {possible}")
        rows.append({"odd_support": s, "orbit": orbit, "multisets": multisets, "pairs": matched})
    return {"bisections": len(splits), "support_orbits": len(rows),
            "multisets": sum(r["multisets"] * r["orbit"] for r in rows),
            "pairs": sum(r["pairs"] * r["orbit"] for r in rows), "survivors": 0, "rows": rows}


if __name__ == "__main__":
    print(json.dumps({"fixed_one": fixed_one(), "fixed_three": fixed_three()}, indent=2))

"""Verify complete orbit coverage and filter the 9-variable cubic parts."""
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
from sys import stderr

from burnside import check, count, rank


def contractions(terms):
    generators = [[0]*9 for _ in range(9)]
    for m in terms:
        check(0 < m < 512 and m.bit_count() == 3, "invalid monomial")
        for i, j, k in permutations(i for i in range(9) if m >> i & 1):
            generators[i][j] ^= 1 << k
    matrices = [[0]*9]
    for row in generators:
        matrices += [[x ^ y for x, y in zip(m, row)] for m in matrices]
    return matrices


def apply(matrix, vector):
    result = 0
    while vector:
        bit = vector & -vector
        result ^= matrix[bit.bit_length()-1]
        vector ^= bit
    return result


def hadamard(a):
    a = list(a)
    for i in range(9):
        d = 1 << i
        for j in range(512):
            if not j & d:
                a[j], a[j+d] = a[j]+a[j+d], a[j]-a[j+d]
    return a


def histogram(it):
    return tuple(sorted(Counter(it).items()))


def ties(ids, key):
    groups = defaultdict(list)
    for i in ids:
        groups[key(i)].append(i)
    return [i for g in groups.values() if len(g) > 1 for i in g]


def distinguish(forms):
    """A succession of necessary invariants of GL-equivalence. Exact integers only."""
    colors = {}
    for i, (_, ranks) in enumerate(forms):
        # Autocorrelation of an integer function of contraction rank.
        # The factor 512 from the second transform is common to all forms.
        w = hadamard(1 << (3*r) for r in ranks)
        corr = hadamard(x*x for x in w)
        colors[i] = list(zip(ranks, corr))
    unresolved = ties(range(len(forms)), lambda i: histogram(colors[i]))

    def radical_profile(i):
        matrices, _ = forms[i]
        c = colors[i]
        return histogram((c[u], histogram(c[v] for v in range(512) if not apply(row, v)))
                         for u, row in enumerate(matrices))

    unresolved = ties(unresolved, radical_profile)

    def pair_profile(i):
        matrices, ranks = forms[i]
        vs = [u for u in range(512) if ranks[u] == 4]

        def profile(u, v):
            a = apply(matrices[u], v)
            return ranks[u ^ v], histogram(
                (ranks[w], ranks[u ^ w], ranks[v ^ w], ranks[u ^ v ^ w], (a & w).bit_count() % 2)
                for w in range(512))

        return histogram(profile(u, v) for u in vs for v in vs)

    unresolved = ties(unresolved, pair_profile)
    check(not unresolved, f"unresolved equivalence tests {unresolved}")


def run():
    forms, inputs = [], []
    for line in Path(__file__).with_name("forms.txt").read_text().splitlines():
        i, *terms = map(int, line.split())
        check(i == len(forms) and terms == sorted(set(terms)), "invalid catalogue")
        matrices = contractions(terms)
        ranks = list(map(rank, matrices))
        check(all(r % 2 == 0 for r in ranks), "nonalternating contraction")
        forms.append((matrices, ranks))
        inputs.append(terms)
    classes, order, orbits = count(9)
    check(len(forms) == orbits == 349, "Burnside count")
    distinguish(forms)
    print(f"GL(9,2) order {order}, conjugacy classes {classes}, distinct orbits {orbits}",
          file=stderr)
    residue = 0
    for i, terms in enumerate(inputs):
        total = sum((-1)**sum(x & a == a for a in terms) for x in range(512))
        if (total + 184) % 16:
            continue
        residue += 1
        bound = sum(512 >> (r//2) for r in forms[i][1])
        if bound >= 184**2:
            print(i, bound, *terms)
    print(f"Residue test leaves {residue} orbits", file=stderr)


if __name__ == "__main__":
    run()

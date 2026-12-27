#!/usr/bin/env python3
"""A direct recomputation on the two marked families. Python 3.11+, no input files.

Each column is a binary incidence vector on minimum words. A coordinate
permutation takes one support system to another iff it induces a bijection
of their distinct rows, including the isolated positions in the ground set.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import factorial, prod


def require(flag):
    if not flag:
        raise ArithmeticError("inconsistent reconstruction")


def power(x, exponent):
    # Polynomial basis, modulus X^5 + X^2 + 1.
    y = 1
    for _ in range(exponent):
        z = 0
        for j in range(5):
            if x >> j & 1:
                z ^= y << j
        while z >= 32:
            z ^= 37 << (z.bit_length() - 6)
        y = z
    return y


marks = [(0, 0), (1, 0), (0, 1), (1, 1), (1, 2),
         (1, 3), (1, 6), (1, 7), (1, 8), (1, 9)]


def minimum(exponent, i):
    a, b = marks[i]
    labels = [a + 32*b] + [j + 32*power(j, exponent) for j in range(1, 32)]
    words = []
    energy = 0
    for u in range(1024):
        w = sum(((x & u).bit_count() & 1) << j for j, x in enumerate(labels))
        d = w.bit_count()
        require((u == 0 and d == 0) or d >= 12)
        energy += (32 - 2*d - (-1)**d)**2
        if d == 12:
            require((w & 1) == 0)
            words.append(w)
    require(energy == 31744)
    return words


def signature(words):
    blocks = Counter()
    for w in words:
        points = [i for i in range(32) if w >> i & 1]
        blocks.update(combinations(points, 4))
    return sum(n == 2 for n in blocks.values())


def columns(words):
    return [sum(((w >> i) & 1) << j for j, w in enumerate(words))
            for i in range(32)]


def split(blocks, c):
    return tuple(b & c for b in blocks) + tuple(b & ~c for b in blocks)


def parts(blocks, cols):
    by_signature = defaultdict(list)
    for c in cols:
        by_signature[tuple((b & c).bit_count() for b in blocks)].append(c)
    return by_signature


def expand(span, x):
    return span + [c ^ x for c in span]


def isomorphisms(left, right):
    if len(left) != len(right):
        return 0
    a, b = map(Counter, (columns(left), columns(right)))
    if sorted(a.values()) != sorted(b.values()):
        return 0
    points = ((1 << len(left)) - 1,)
    # Fix successive independent source columns. A dependent column is
    # a specific xor and its multiplicity is tested when it first enters
    # the span. At a leaf the joint distribution on a basis is known.
    schedule = []
    blocks, span = points, [0]
    while rem := set(a).difference(span):
        choices = parts(blocks, sorted(rem))
        key = min(choices, key=lambda k: (len(choices[k]), k))
        c = choices[key][0]
        span = expand(span, c)
        m = len(span)//2
        schedule.append((key, [a[u] for u in span[m:]]))
        blocks = split(blocks, c)
    require(len(schedule) == (10 if len(left) == 310 else 9))

    def branch(j, groups, target):
        if j == len(schedule):
            return 1
        key, multiplicities = schedule[j]
        total = 0
        for x in set(b).difference(target):
            if b[x] != multiplicities[0]:
                continue
            if any((group & x).bit_count() != count
                   for group, count in zip(groups, key, strict=True)):
                continue
            if all(b[y ^ x] == count for y, count in
                   zip(target, multiplicities, strict=True)):
                total += branch(j+1, split(groups, x), expand(target, x))
        return total

    require(a[0] == b[0])
    return branch(0, points, [0]) * prod(factorial(n) for n in a.values())


def main():
    groups = defaultdict(list)
    print("exponent tag supports q symmetry")
    for e in (3, 5):
        for i in range(10):
            words = minimum(e, i)
            q = signature(words)
            size = isomorphisms(words, words)
            print(e, i, len(words), q, size)
            require(size > 0)
            groups[q].append((e, i, words, size))
    require(len(groups) == 19 and len(groups[10050]) == 2)
    x, y = groups[10050]
    count = isomorphisms(x[2], y[2])
    require(x[1] == y[1] == 2 and count == x[3] == y[3])
    print("cross-isomorphisms", count)
    print("labelled systems", sum(factorial(32)//g[0][3] for g in groups.values()))


if __name__ == "__main__":
    main()

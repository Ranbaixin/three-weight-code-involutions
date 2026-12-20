"""Count GL(n,2)-orbits on alternating three-forms using rational canonical form."""
from collections import Counter
from itertools import combinations
from math import prod


def check(condition, message):
    if not condition:
        raise ValueError(message)


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def irreducibles(n):
    # Bit i is the coefficient of X^i. Exclude X since we count invertible maps.
    for p in range(3, 1 << (n+1), 2):
        if all(remainder(p, q) for q in range(3, 1 << ((p.bit_length()-1)//2+1), 2)):
            yield p


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
    return result


def partitions(n, cap):
    if not n:
        yield ()
    for i in range(1, min(n, cap)+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest


def primary(p, parts):
    """Columns of companion blocks for p^e and the size of their centralizer."""
    q = 1 << (p.bit_length()-1)
    columns = []
    for e in parts:
        a = 1
        for _ in range(e):
            a = multiply(a, p)
        d = a.bit_length()-1
        s = len(columns)
        columns.extend(1 << (s+j) for j in range(1, d))
        columns.append((a ^ (1 << d)) << s)
    power = sum(min(i, j) for i in parts for j in parts)
    numerator, denominator = q**power, 1
    for m in Counter(parts).values():
        for j in range(1, m+1):
            numerator *= q**j-1
            denominator *= q**j
    check(numerator % denominator == 0, "nonintegral centralizer")
    return columns, numerator // denominator


def classes(n):
    polys = list(irreducibles(n))

    def rec(start, left):
        if left == 0:
            yield [], 1
            return
        for index in range(start, len(polys)):
            p = polys[index]
            d = p.bit_length()-1
            if d > left:
                break
            for total in range(1, left//d+1):
                for partition in partitions(total, total):
                    u, size = primary(p, partition)
                    for v, tail_size in rec(index+1, left-d*total):
                        yield u + [x << len(u) for x in v], size * tail_size

    yield from rec(0, n)


def count(n):
    group = prod((1 << n)-(1 << i) for i in range(n))
    triples = [sum(1 << i for i in t) for t in combinations(range(n), 3)]
    index = {u: i for i, u in enumerate(triples)}
    mass = total = num_classes = 0
    for cols, centralizer in classes(n):
        check(len(cols) == rank(cols) == n, "singular class")
        check(group % centralizer == 0, "class size")
        size = group // centralizer
        mass += size
        num_classes += 1
        supports = [[1 << i for i in range(n) if c >> i & 1] for c in cols]
        rows = []
        for r, (a, b, c) in enumerate(combinations(supports, 3)):
            column = 1 << r  # subtract the identity in characteristic two
            for i in a:
                for j in b:
                    for k in c:
                        if (i | j | k) in index:
                            column ^= 1 << index[i | j | k]
            rows.append(column)
        total += size << (len(triples) - rank(rows))
    check(mass == group and total % group == 0, "incomplete conjugacy count")
    return num_classes, group, total // group


if __name__ == "__main__":
    for n in range(3, 10):
        print(n, *count(n))

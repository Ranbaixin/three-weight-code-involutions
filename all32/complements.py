"""Check the two orbit sizes on the displayed complements in each model.

Uses only the Python standard library. All 1024 complements are formed.
The universal classification and the full group calculation are in Lean.
"""
from collections import Counter

ONES = 2**32 - 1


def check(condition):
    if not condition:
        raise ValueError("inconsistent model or transcript")


def multiply(x, y):
    value = 0
    for i in range(5):
        if (y >> i) & 1:
            value ^= x << i
    for i in range(8, 4, -1):
        if (value >> i) & 1:
            value ^= 0b100101 << (i - 5)
    return value


def power(x, exponent):
    result = 1
    for _ in range(exponent):
        result = multiply(x, result)
    return result


def permutations():
    for shift in range(5):
        for a in range(1, 32):
            row = [multiply(a, power(x, 2**shift)) for x in range(32)]
            for b in range(32):
                yield tuple(t ^ b for t in row)


def mask(bits):
    return sum(i << j for j, i in enumerate(bits))


def span(rows):
    seq = [0]
    for v in rows:
        seq.extend([v ^ x for x in seq])
    check(len(seq) == len(set(seq)))
    return seq


def complement(basis, choice):
    return [w ^ (ONES if (choice >> i) & 1 else 0) for i, w in enumerate(basis)]


def main():
    group = set(permutations())
    check(len(group) == 4960)
    check(all(sorted(p) == list(range(32)) for p in group))
    spectra = {(310, 527, 186): 32, (246, 527, 250): 992}
    for e in (3, 5):
        cols = [x + 32 * power(x, e) for x in range(32)]
        rows = [mask((v >> i) & 1 for v in cols) for i in range(10)]
        parent = set(span([ONES, *rows]))
        check(Counter(w.bit_count() for w in parent) ==
              {0: 1, 12: 496, 16: 1054, 20: 496, 32: 1})
        # Projection along the all-ones line sends each chosen row to its
        # original row. Distinct choices therefore give different subspaces.
        counts = Counter()
        for j in range(1024):
            basis = complement(rows, j)
            module = span(basis)
            check(ONES not in module and parent.issuperset(module))
            hist = Counter(w.bit_count() for w in module)
            check(set(hist) == {0, 12, 16, 20})
            profile = (hist[12], hist[16], hist[20])
            z = sum(all((r >> i) & 1 == 0 for r in basis) for i in range(32))
            check(z == int(profile == (310, 527, 186)))
            counts[profile] += 1
        check(counts == spectra)
        for c in (0, 1):
            # Adding c to x^e changes only the constant bit of the second component.
            basis = complement(rows, c << 5)
            code = set(span(basis))
            images = set()
            for p in group:
                changed = [mask((v >> i) & 1 for i in p) for v in basis]
                check(all(r in parent for r in changed))
                images.add(tuple(sorted(span(changed))))
            profile = tuple(sum(w.bit_count() == a for w in code) for a in (12, 16, 20))
            check(len(images) == counts[profile])
            print(f"e={e} c={c} A12,A16,A20={profile} orbit={len(images)} "
                  f"stabilizer={len(group) // len(images)}")


if __name__ == "__main__":
    main()

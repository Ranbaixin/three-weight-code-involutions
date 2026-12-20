"""Alternative coverage check against the published weight enumerator of RM(3,9)."""
from ast import literal_eval
from collections import defaultdict
from pathlib import Path
from math import prod
import subprocess
import sys

# These are exponents of the signs F. Mask 0 is the constant term.
POLYNOMIALS = [
    [0, 7, 19, 21, 42, 50, 52, 67, 140, 304],
    [0, 33, 37, 74, 288, 290, 400],
    [0, 5, 37, 74, 290, 400],
    [0, 37, 74, 144, 290, 400],
    [0, 7, 32, 33, 34, 81, 137, 160, 162, 256, 257, 260, 264, 268, 289],
    [0, 13, 26, 193, 273, 292],
    [0, 13, 26, 193, 257, 273, 288, 292],
    [0, 4, 5, 13, 26, 36, 193, 260, 273, 292],
]


def require(test):
    if not test:
        raise ValueError("failed weight-164 certificate")


def chi(x):
    return (-1)**(x.bit_count() % 2)


def run(executable, report=None):
    # Compare the full search with the small certificate, and the certificate
    # with the actual mask lists appearing in the kernel computation.
    if report:
        hits = [list(map(int, row.split()[1:])) for row in Path(report).read_text().splitlines()
                if row.startswith("ANF ")]
        require(sorted(hits) == sorted(POLYNOMIALS))
    lean = Path(__file__).resolve().parents[1].joinpath("NormalForm.lean").read_text()
    lists = lean.split("def polynomials :", 1)[1].split("!", 1)[1].split("def evaluate", 1)[0]
    terms_lean = literal_eval(lists.strip())
    require(terms_lean[1:] == POLYNOMIALS[1:])
    points = range(512)
    shifts = defaultdict(set)
    survivors = []
    for terms in POLYNOMIALS:
        require(all(m in points and m.bit_count() <= 3 for m in terms))
        cubic = tuple(m for m in terms if m.bit_count() == 3)
        sign = [(-1)**sum(x & m == m for m in terms) for x in points]
        require(sign.count(1) == 164)
        w = [sum(s * chi(x & i) for x, s in enumerate(sign)) for i in points]
        for a in points:
            translate = bytes(1 + sign[x ^ a] for x in points)
            require(translate not in shifts[cubic])
            shifts[cubic].add(translate)
            if sign[a] != 1:
                continue
            if all(v*chi(a & i) <= 72 and (v*chi(a & i)-8) % 32 == 0
                   for i, v in enumerate(w)):
                survivors.append(translate)

    data = "".join(" ".join(map(str, terms)) + "\n" for terms in shifts)
    sizes = list(map(int, subprocess.check_output([executable], input=data, text=True).split()))
    # Different stabilizer sizes imply different GL orbits.
    require(sizes == [768, 82944, 8064, 4608])
    group = prod(512 - 2**i for i in range(9))
    require(all(group % k == 0 for k in sizes))
    total = sum(len(s) * (group//k) for s, k in zip(shifts.values(), sizes, strict=True))
    # https://langevin.univ-tln.fr/project/cubics/rm-3-9.txt
    require(total == 756987922760787925401600)
    require(len(survivors) == 1)
    for x, value in enumerate(survivors[0]):
        h = sum(1 << i for i in range(3) if not x & (3 << (2*i)))
        p = 0xefe0fbf4efd33804 >> (x % 64) & 1
        require(value == 1 + (-1)**p * chi((x >> 6) & h))
        # Shear to the symmetric representative in NormalForm.lean.
        y = x ^ (((x & 20).bit_count() % 2) << 6) ^ (((x & 6).bit_count() % 2) << 8)
        require(value == 1 + (-1)**sum(y & m == m for m in terms_lean[0]))
    print("Stabilizers", *sizes)
    print("Weight 164", total, "translated representatives passing Walsh tests", len(survivors))


if __name__ == "__main__":
    run(*sys.argv[1:])

"""Reproduce the two literature comparisons in LITERATURE.md with Python 3.10+."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re

# Kiermaier et al., Appendix A, q=2, n=48, k=8, w=[20,24,28].
# https://doi.org/10.1007/s10623-022-01118-z
# Columns encoded with the top generator row as the least significant bit.
APPENDIX = [225, 81, 201, 121, 5, 245, 13, 109, 29, 34, 50, 106, 122, 230,
            118, 46, 238, 222, 67, 51, 139, 75, 235, 7, 215, 247, 239, 31,
            36, 148, 84, 180, 140, 108, 220, 188, 72, 168, 232, 152, 176,
            1, 2, 4, 8, 16, 32, 64]


def histogram(columns):
    if len(columns) != 48 or len(set(columns)) != 48 or 0 in columns:
        raise ValueError("expected 48 distinct nonzero columns")
    spectrum = Counter(sum((u & c).bit_count() % 2 for c in columns) for u in range(256))
    if spectrum != {0: 1, 20: 75, 24: 99, 28: 81}:
        raise ValueError(spectrum)
    incidence = Counter({x: 0 for x in columns})
    for x, y, z in combinations(columns, 3):
        if x ^ y ^ z == 0:
            incidence.update((x, y, z))
    return dict(sorted(Counter(incidence.values()).items()))


def examples():
    source = Path(__file__).with_name("Witness.lean").read_text()
    rows = [list(map(int, s.split(","))) for s in re.findall(r"!\[([01,]+)\]", source)]
    witness = [sum(b << i for i, b in enumerate(col)) for col in zip(*rows, strict=True)]
    a, b = histogram(APPENDIX), histogram(witness)
    if a != {2: 1, 3: 10, 4: 12, 5: 20, 6: 5} or b != {2: 3, 3: 3, 4: 21, 5: 15, 6: 6}:
        raise ValueError((a, b))
    print("Appendix A", a)
    print("Witness", b)


def gb5():
    # Exponent sets of the four degree-4 quasi-cyclic construction blocks.
    # https://www.codetables.de/BKLC/BKLC.php?q=2&n=48&k=10
    blocks = ((8, 5, 4, 3, 2, 0), (11, 10, 9, 8, 6, 5, 3, 2), (5, 4, 3, 0),
              (11, 10, 9, 8, 7, 6, 5, 3, 2, 1))
    words = {0}
    for i in range(12):
        row = sum(1 << (12*j + (k+i) % 12) for j, block in enumerate(blocks) for k in block)
        words |= {x ^ row for x in words}
    spectrum = Counter(x.bit_count() for x in words)
    if spectrum != {0: 1, 20: 330, 24: 388, 28: 276, 32: 27, 36: 2}:
        raise ValueError(spectrum)
    # A plane of dimension two meets every codimension-one subspace nontrivially.
    x, y = 0x3edf0f7bc7ad, 0xd3eff0c7bd7a
    if not all(w in words and w.bit_count() == 32 for w in (x, y, x ^ y)):
        raise ValueError("missing constant-weight plane")
    print("GB5", dict(sorted(spectrum.items())), "weight-32 plane verified")


if __name__ == "__main__":
    examples()
    gb5()

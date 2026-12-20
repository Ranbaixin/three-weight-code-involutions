"""Independently enumerate the binary row space of the matrix in Witness.lean."""
from collections import Counter
from pathlib import Path
import re


def verify(rows):
    if len(rows) != 8 or any(len(row) != 48 for row in rows):
        raise ValueError("expected an 8 by 48 matrix")
    cols = list(zip(*rows))
    if (0,) * 8 in cols or len(set(cols)) != 48:
        raise ValueError("zero or repeated binary column")
    words = {tuple(sum(a for i, a in enumerate(col) if u >> i & 1) % 2
                   for col in cols) for u in range(256)}
    spectrum = Counter(map(sum, words))
    if spectrum != {0: 1, 20: 75, 24: 99, 28: 81}:
        raise ValueError(f"unexpected weight distribution {spectrum}")
    cycle = [3 * (i // 3) + (i + 1) % 3 for i in range(48)]
    if any(tuple(w[i] for i in cycle) not in words for w in words):
        raise ValueError("row space is not invariant under the 16 rotations")
    return spectrum


if __name__ == "__main__":
    text = Path(__file__).with_name("Witness.lean").read_text()
    data = text.split("def rows", 1)[1].split("def encode", 1)[0]
    matrix = [tuple(map(int, s.split(","))) for s in re.findall(r"!\[([01,]+)\]", data)]
    print("projective [48,8] with 16 triples:", dict(sorted(verify(matrix).items())))

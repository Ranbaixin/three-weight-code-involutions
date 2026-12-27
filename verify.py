"""Recheck the relaxation and, optionally, four public examples. Python 3.10+."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path

# Endpoints and explicit weight distributions from Puncture.best.
EXPECTED = [
    (12, (123, 3, 129)), (12, (139, 3, 113)), (12, (155, 3, 97)),
    (12, (171, 3, 81)), (9, (175, 27, 53)), None,
]


def require(ok, where):
    if not ok:
        raise ValueError(where)


def polynomial(n, w):
    """Coefficients through degree 4 of (1-t)^w (1+t)^(n-w)."""
    v = [1, 0, 0, 0, 0]
    for i in range(n):
        factor = -1 if i < w else 1
        for j in range(4, 0, -1):
            v[j] += factor * v[j - 1]
    return v[1:]


def table(z):
    rows = [polynomial(48 - z, w) for w in (0, 20, 24, 28)]
    feasible = {}
    # Enumerate nonnegative triples summing to 255, without a prior bound on p.
    for a in range(256):
        for b in range(256 - a):
            c = 255 - a - b
            if 48 + 8 * (a - c) != 256 * z:
                continue
            p, r = divmod(48**2 + 64 * (a + c) - 256 * 48, 512)
            if r or p < comb(z, 2):
                continue
            dual = [sum(k * x for k, x in zip(col, (1, a, b, c)))
                    for col in zip(*rows)]
            if any(y < 0 or y % 256 for y in dual):
                continue
            feasible.setdefault(p, set()).add((a, b, c))
    return feasible


def verify_relaxation():
    for z, endpoint in enumerate(EXPECTED):
        rows = table(z)
        if endpoint is None:
            require(not rows, f"unexpected witness at {z}")
            print(f"z={z}  empty")
        else:
            p, triple = endpoint
            require(rows and max(rows) == p and triple in rows[p], f"endpoint {z}")
            print(f"z={z}  maximum {p}  witness {triple}")


def check_example(cols):
    require(len(cols) == 48 and all(type(x) is int and 0 <= x < 256 for x in cols),
            "expected 48 eight-bit columns")
    weights = Counter(sum((x & c).bit_count() % 2 for c in cols) for x in range(256))
    require(weights[0] == 1 and set(weights) <= {0, 20, 24, 28}, "dimension or weights")
    s = Counter(i ^ j for i, j in combinations(cols, 2))
    require(sum(s.values()) == comb(48, 2), "pair convention")
    for a in range(1, 256):
        require(s[0] - 8 <= s[a] <= 16 - s[0], f"one label {a}")
    for a, b in combinations(range(1, 256), 2):
        require(s[0] + s[a] + s[b] + s[a ^ b] <= 25, f"two labels {a},{b}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, help="pinned cases.json from the earlier examples")
    args = parser.parse_args()
    verify_relaxation()
    if args.cases:
        data = args.cases.read_bytes()
        require(sha256(data).hexdigest() ==
                "521afe0962cb4ff66b4b992db45d0182b8a3dbc172d46c7c525c27bb46aee821",
                "examples file has changed")
        cols = json.loads(data)["columns"]
        for name in ("P", "I", "II", "III"):
            check_example(cols[name])
            print(f"example {name}  255 labels and 32385 distinct unordered label pairs checked")


if __name__ == "__main__":
    main()

"""Check the numerical inputs actually printed in the v1 LaTeX manuscript.

Run the full search first to verify unrestricted/expected.txt. This program
checks transcription and elementary calculations, not search completeness.
"""
from collections import Counter
from math import prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PAPER = (ROOT / "preprint/codes48.tex").read_text(encoding="utf-8")
REPORT = (ROOT / "unrestricted/expected.txt").read_text().splitlines()


def check(condition, label):
    if not condition:
        raise ValueError(label)


def table_rows():
    tables = re.findall(r"\\begin\{tabular\}.*?\n(.*?)\\end\{tabular\}", PAPER, re.S)
    return [[[entry.strip().strip("$") for entry in line[:-2].split("&")]
             for line in table.strip().splitlines() if line.endswith("\\\\")]
            for table in tables]


def chi(mask):
    return 1 - 2 * (mask.bit_count() % 2)


def model(x):
    support = sum(1 << i for i in range(3) if not (x & (3 << (2*i))))
    bit = ((x & 21 == 0) + (x & 42 == 0) + (support & ~(x >> 6)).bit_count()) % 2
    return 2 * bit - 1


def transform(f, mask):
    return sum(value * chi(x & mask) for x, value in enumerate(f))


def signs(rows, spectrum):
    expected = [list(map(int, s.split()[1:])) for s in REPORT if s.startswith("ANF ")]
    check(len(rows) == len(expected) == 8, "number of polynomials")
    for i, ((index, cubic, lower, witness), terms) in enumerate(zip(rows, expected), 1):
        high = list(map(int, cubic.split(",")))
        low = list(map(int, lower.split(",")))
        check(int(index) == i and sorted(high + low) == terms, f"masks in row {i}")
        check(all(m.bit_count() == 3 for m in high) and
              all(m.bit_count() < 3 for m in low), f"degrees in row {i}")
        f = [(-1)**sum(x & m == m for m in terms) for x in range(512)]
        check(f.count(1) == 164, f"positive count in row {i}")
        if i > 1:
            check(transform(f, int(witness)) == -104, f"excluded frequency in row {i}")
        else:
            for x in range(512):
                y = x ^ ((x & 20).bit_count() % 2 << 6) ^ ((x & 6).bit_count() % 2 << 8)
                check(f[y ^ 511] == model(x), f"normal form at {x}")
    f = [model(x) for x in range(512)]
    w = [transform(f, u) for u in range(512)]
    check([w[1 << i] for i in range(9)] == [72]*6 + [40]*3, "basis coefficients")
    check(Counter(w) == dict(zip(map(int, spectrum[0][1:]), map(int, spectrum[1][1:]),
                                 strict=True)), "Walsh histogram")
    for last, sizes in [(-1, [2,6,6,6,6,6,6,10]), (1, [4,4,4,8,4,8,8,8])]:
        values = [6 - sum(chi(b & t) for t in (1,2,4)) + last*chi(b) for b in range(8)]
        check(values == sizes and ",".join(map(str, sizes)) in PAPER, "layer sizes")
    print("Eight inputs, seven Walsh obstructions, affine change, spectrum and two profiles OK")


def witness():
    source = PAPER.split(r"\begin{array}", 1)[1].split(r"\end{array}", 1)[0]
    cols = list(map(int, re.findall(r"\d+", source)))
    check(len(cols) == len(set(cols)) == 48 and 0 < min(cols) <= max(cols) < 256, "columns")
    matrix = (ROOT / "Witness.lean").read_text().split("def rows")[1].split("def encode")[0]
    rows = [list(map(int, r.split(","))) for r in re.findall(r"!\[([01,]+)\]", matrix)]
    check([sum(b << i for i, b in enumerate(col)) for col in zip(*rows, strict=True)]
          == cols, "matrix differs from Witness.lean")
    words = Counter(sum((c & x).bit_count() % 2 for c in cols) for x in range(256))
    check(words == {0: 1, 20: 75, 24: 99, 28: 81}, "eight-dimensional example")
    extended = words + Counter({48-w: n for w, n in words.items()})
    check(extended == {0: 1, 20: 156, 24: 198, 28: 156, 48: 1}, "all-one extension")
    for counts in (words, extended):
        for w in (20,24,28):
            check(f"+{counts[w]}x^{{{w}}}" in PAPER, "weight enumerator transcription")
    print("48 distinct columns, all 256 messages and the 512-word extension OK")


def enumeration(direct, inverse, bounds):
    for method, rows in (("direct", direct), ("inverse", inverse)):
        for row in rows:
            numbers = [x for x in row[1:] if x != "---"]
            text = f"{method} n0 {row[0]} counts " + " ".join(numbers)
            if method == "inverse" and row[0] == "4":
                text += " 0"
            check(text in REPORT, text)
    lines = [s.split() for s in REPORT if s.startswith("form ")]
    check(len(lines) == 7, "cubic parts after both filters")
    for line, values in zip(lines, zip(*(row[1:] for row in bounds), strict=True), strict=True):
        i, bound, count, accepted = values
        check((line[1], line[7], line[9]) == (i, count, accepted), f"sign totals for {i}")
        check(any(s.startswith(f"{i} {bound} ") for s in REPORT), f"rank bound for {i}")
    group = prod(512 - 2**i for i in range(9))
    sizes = [768, 82944, 8064, 4608]
    check("Stabilizers " + " ".join(map(str, sizes)) in REPORT, "stabilizers")
    total = sum(512*(group//a)*b for a,b in zip(sizes,[1,3,1,3]))
    check(str(group) in PAPER and str(total) in PAPER and total == 756987922760787925401600,
          "orbit count")
    for a in range(22):
        fourth = 216**4 + a*72**4 + (63-3*a)*40**4 + (280+3*a)*8**4 + (168-a)*24**4
        check(fourth == 512*(36864*(a-7) + 512**2 + 192*(216**2-512) - 8192*511),
              "fourth moment in Appendix B")
    print("Two prefix tables, seven rank bounds, orbit mass and fourth moment OK")


if __name__ == "__main__":
    polynomials, spectrum, direct, inverse, declarations, bounds = table_rows()
    signs(polynomials[1:], spectrum)
    witness()
    enumeration(direct[1:], inverse[1:], bounds)

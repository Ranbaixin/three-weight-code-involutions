"""Recompute the five-step witnesses in ShortBinaryCodes. Python 3.10+, standard library."""

import argparse
import hashlib
import json
import re
from collections import namedtuple
from functools import reduce
from operator import xor
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


# GF(32), little-endian polynomial coefficients, modulus X^5 + X^2 + 1.
# Exponents 0..30 encode nonzero elements. The extra digit 31 denotes zero.
BASIS = (1, 2, 4, 8, 16)
MATCH = (1, 29, 22, 17, 25)  # Images on BASIS from Hyper32Iso.matchPerm.
EXP = [1]
for _ in range(30):
    last = EXP[-1]
    EXP.append((last << 1) ^ (37 if last & 16 else 0))
EXP.append(0)
LOG = tuple(EXP.index(x) for x in range(32))


def mul(x, y):
    return EXP[(LOG[x] + LOG[y]) % 31] if x and y else 0


def inverse(p):
    return tuple(p.index(x) for x in range(32))


R = [tuple(mul(d, x) for x in range(32)) for d in EXP[:31]]
F = [tuple(EXP[(LOG[x] << i) % 31] if x else 0 for x in range(32)) for i in range(5)]
M = tuple(reduce(xor, (v for bit, v in zip(BASIS, MATCH) if x & bit), 0) for x in range(32))
N = inverse(M)


def interpolation_matrix():
    """Invert evaluation of the five Frobenius monomials on BASIS over GF(32)."""
    rows = [[f[x] for f in F] + [int(x == y) for y in BASIS] for x in BASIS]
    for j in range(5):
        pivot = next(i for i in range(j, 5) if rows[i][j])
        rows[pivot], rows[j] = rows[j], rows[pivot]
        unit = EXP[-LOG[rows[j][j]] % 31]
        rows[j] = [mul(unit, x) for x in rows[j]]
        for i in range(5):
            if i != j:
                d = rows[i][j]
                rows[i] = [x ^ mul(d, y) for x, y in zip(rows[i], rows[j])]
    return [row[5:] for row in rows]


DECODER = interpolation_matrix()


def coefficients(p):
    return tuple(LOG[reduce(xor, (mul(d, p[x]) for d, x in zip(row, BASIS)))]
                 for row in DECODER)


def normalizations(c):
    """Tag and left/right corrections, in cyclic shift r then Frobenius b order."""
    for r, d in enumerate(c):
        e = c[(r + 1) % 5]
        if d == 31 or e == 31:
            continue
        delta = d - e
        # Make coefficients r and r+1 both one, as in Peer32MetricTag.norm.
        u = delta * pow(1 << r, -1, 31) % 31
        base = [c[(r + j) % 5] for j in (2, 3, 4)]
        for b in range(5):
            a = -((d + delta) << b) % 31
            v = (-r - b) % 5
            tag = 0
            for j, g in enumerate(base, 2):
                w = g - d + ((1 << j) - 1) * delta
                tag = 32 * tag + ((w << b) % 31 if g != 31 else 31)
            yield tag, (a, b, u, v)


def canonical(c):
    candidates = list(normalizations(c))
    if not candidates:
        check(c.count(31) == 4, "unexpected frame without adjacent coefficients")
        return -1, []  # The one-term class in the even layers.
    tag = min(t for t, _ in candidates)
    return tag, [corr for t, corr in candidates if t == tag]


def pack(digits):
    return sum(digit << (5 * j) for j, digit in enumerate(digits))


def generate():
    """Search before opening any source files. Keep the first word for each tag."""
    frontier = [((), M)]
    words = {}
    sizes = []
    for length in range(1, 6):
        representatives = {}
        for path, p in frontier:
            tag, ties = canonical(coefficients(p))
            representatives.setdefault(tag, (path, p))
            if length % 2 and tag not in words:
                check(ties, "unexpected one-term class at odd length")
                # Backtrack with two zero rotations for each missing pair of steps.
                digits = path + (0,) * (5 - length) + ties[0]
                words[tag] = pack(digits) | (int(len(ties) == 1) << 40) | (tag << 41)
        sizes.append(len(representatives))
        if length < 5:
            edge = N if length % 2 else M
            frontier = [(path + (i,), tuple(edge[rot[x]] for x in p))
                        for path, p in representatives.values() for i, rot in enumerate(R)]
    check(words.keys() == representatives.keys(), "different final tag set")
    return [words[tag] for tag in sorted(words)], sizes


def endpoint(frame):
    """Normalize the five basis images under left multiplication by H, without polynomial tags."""
    inv = EXP[-LOG[frame[0]] % 31]
    scaled = tuple(mul(inv, x) for x in frame)
    return min(tuple(f[x] for x in scaled) for f in F)


Row = namedtuple("Row", "index word x y z t a b u v large c2 c3 c4 tag size")


def verify(words):
    """Check unpacked paths on all 32 inputs and count distinct endpoint frames."""
    rows = []
    points = set()
    frames = [tuple(rot[f[j]] for j in BASIS) for f in F for rot in R]
    for index, word in enumerate(words):
        digits = tuple((word >> (5 * j)) & 31 for j in range(8))
        x, y, z, t, a, b, u, v = digits
        tag, large = word >> 41, (word >> 40) & 1
        check(max(digits) < 31 and max(b, v) < 5 and 0 <= tag < 32768, f"row {index}: digit")
        check(not rows or rows[-1].tag < tag, f"row {index}: tag order")
        c = (0, 0, tag >> 10, (tag >> 5) & 31, tag & 31)
        best, ties = canonical(c)
        # In Peer32MetricTag, r + b = 0 means v = 0. When v = b = 0, also r = 0.
        for _, bb, _, vv in ties:
            if large or vv == 0:
                check(vv == bb == 0, f"row {index}: tie")
        check(tag == best, f"row {index}: unstable tag")
        poly = []
        for j in range(32):
            h = M[R[u][F[v][j]]]
            h = N[R[x][h]]
            h = M[R[y][h]]
            h = N[R[z][h]]
            h = M[R[t][h]]
            value = reduce(xor, (mul(EXP[k], f[j]) for k, f in zip(c, F)))
            check(value == R[a][F[b][h]], f"row {index}: path at {j}")
            poly.append(value)
        check(len(set(poly)) == 32, f"row {index}: not a permutation")
        cosets = [endpoint(tuple(poly[j] for j in frame)) for frame in frames]
        # Peer32MetricCount.single uses just the first 31 rotations for a small row.
        used = cosets if large else cosets[:31]
        orbit = set(used)
        check(len(orbit) == len(used) and orbit == set(cosets), f"row {index}: orbit size")
        check(points.isdisjoint(orbit), f"row {index}: overlap")
        points.update(orbit)
        rows.append(Row(index, word, *digits, large, *c[2:], tag, len(orbit)))
    check(endpoint(BASIS) not in points, "identity endpoint included")
    check(len(points) == 64511 and len(words) == 425, "incomplete endpoint count")
    return rows


def numbers(text):
    return tuple(int(s) for s in text.split(","))


def one(pattern, text, name):
    found = re.findall(pattern, text, re.MULTILINE)
    check(len(found) == 1, f"missing or duplicate {name}")
    return found[0]


def compare_primitives(src):
    """All source numbers are read on the comparison side only."""
    for module, name, p in (("Sep32Rotation", "R", R[1]),
                            ("Peer32Generators", "frobenius", F[1]),
                            ("Hyper32Iso", "matchPerm", M)):
        pattern = (rf"^def {name} : P where\s+"
                   r"toFun := !\[([\d,\s]+)\]\s+invFun := !\[([\d,\s]+)\]")
        a, b = one(pattern, src[module], name)
        check((numbers(a), numbers(b)) == (p, inverse(p)), f"mismatch in {name}")

    exps = one(r"^def doublePower .*? := !\[([\d,\s]+)\]$", src["Peer32MetricH"], "doublePower")
    check(numbers(exps) == BASIS, "doublePower")
    sizes = one(r"^def size .*? := if f then (\d+) else (\d+)$", src["Peer32MetricCount"], "size")
    check(sizes == ("155", "31"), "size")
    poly = src["Peer32MetricPoly"]
    cols = one(r"^def columns .*? := !\[([\d,\s]+)\] j$", poly, "columns")
    check(numbers(cols) == BASIS, "columns")
    matrix = one(r"^def readMatrix .*? :=\s+!\[([\d,\s!\[\]]+)\]$", poly, "readMatrix")
    row_pattern = r"!\[(\d+(?:,\s*\d+){4})\]"
    check(re.fullmatch(row_pattern + r"(?:,\s*" + row_pattern + r"){4}", matrix), "matrix shape")
    entries = re.findall(row_pattern, matrix)
    check([numbers(e) for e in entries] == [tuple(LOG[d] for d in row) for row in DECODER],
          "readMatrix")

    fast = src["Peer32MetricFast"]
    for name, perms in (("rtab", R), ("ftab", F)):
        nums = one(rf"^def {name} .*? :=\s+!\[([\d,\s]+)\]$", fast, name)
        check(numbers(nums) == tuple(map(pack, perms)), name)
    for name, p in (("mtab", M), ("ntab", N)):
        check(int(one(rf"^def {name} := (\d+)$", fast, name)) == pack(p), name)


PART = re.compile(
    r"theorem part(\d+)_(\d+) : Segment (\d+) (\d+) (\d+) :=\s+"
    r"(?:by\s+let entries : List ℕ := \[([\d,\s]+)\]\s+"
    r"exact \(certified entries (\d+) (\d+) (\d+) \(by unfold entries; decide \+kernel\)\)\.1"
    r"|glue part(\d+)_(\d+) part(\d+)_(\d+) \(by decide \+kernel\) \(by decide \+kernel\))"
)


def structure():
    for i in range(0, 425, 85):
        leaves = [(j, j + 17, None) for j in range(i, i + 85, 17)]
        joins = [(i, j, j - 17) for j in range(i + 34, i + 86, 17)]
        yield f"Peer32MetricBlock{i}", leaves + joins
    yield "Peer32MetricTable", [(0, j, j - 85) for j in range(170, 426, 85)]


def compare_segments(src, rows):
    segments = []
    namespace = "LeanPool.ShortBinaryCodes.General.Peer32.Metric"
    for module, expected in structure():
        pieces = src[module].split("\nnamespace " + namespace + "\n")
        check(len(pieces) == 2, f"{module}: missing or repeated namespace")
        body = pieces[1].strip()
        for start, stop, split in expected:
            label = f"{module} rows [{start}, {stop})"
            m = PART.match(body)
            check(m, f"{label}: unrecognized segment")
            body = body[m.end():].lstrip()
            low = rows[start - 1].tag + 1 if start else 0
            high = rows[stop - 1].tag + 1
            mass = sum(r.size for r in rows[start:stop])
            check(tuple(map(int, m.group(1, 2, 3, 4, 5))) == (start, stop, low, high, mass),
                  f"{label}: header")
            if split is None:
                check(m[6] and tuple(map(int, m.group(7, 8, 9))) == (low, high, mass),
                      f"{label}: certificate")
                data = numbers(m[6])
                check(len(data) == stop - start, f"{label}: row count")
                for i, value in enumerate(data, start):
                    check(rows[i].word == value, f"{label}: packed witness {i}")
            else:
                check(m[10] and tuple(map(int, m.group(10, 11, 12, 13))) ==
                      (start, split, split, stop), f"{label}: join")
            segments.append((module, start, stop, low, high, mass))
        check(body == "end " + namespace, f"{module}: unexpected trailing data")
    return segments


def read_sources(root):
    modules = ["Sep32Rotation", "Peer32Generators", "Hyper32Iso",
               "Peer32MetricPoly", "Peer32MetricFast", "Peer32MetricH", "Peer32MetricCount"]
    modules.extend(name for name, _ in structure())
    sources = {}
    for name in modules:
        p = root / (name + ".lean")
        check(not p.is_symlink() and p.is_file() and p.stat().st_size <= 2**20,
              f"expected a regular source file: {p.name}")
        sources[name] = p.read_bytes().decode("utf-8").replace("\r\n", "\n")
    return sources


def tsv(header, records):
    lines = ["\t".join(header.split())] + ["\t".join(map(str, row)) for row in records]
    return ("\n".join(lines) + "\n").encode("ascii")


def run(root, out):
    check(root.is_dir(), "expected the ShortBinaryCodes directory")
    check(not out.exists() and not out.is_symlink(), "use a new output directory")
    check(root.resolve() not in out.resolve().parents, "keep outputs outside the source tree")
    words, sizes = generate()
    rows = verify(words)
    sources = read_sources(root)
    compare_primitives(sources)
    segments = compare_segments(sources, rows)
    tables = {
        "rows.tsv": tsv(" ".join(Row._fields), rows),
        "segments.tsv": tsv("module start stop low high size", segments),
    }
    full = sum(row.large for row in rows)
    summary = {
        "exact_rows": len(rows), "orbits_155": full, "orbits_31": len(rows) - full,
        "distinct_endpoints": sum(row.size for row in rows),
        "representatives_at_lengths_1_to_5": sizes, "segments": len(segments),
        "source_sha256_lf": {k + ".lean": hashlib.sha256(v.encode()).hexdigest()
                             for k, v in sources.items()},
        "table_sha256": {k: hashlib.sha256(v).hexdigest() for k, v in tables.items()},
    }
    out.mkdir(mode=0o700)
    for name, payload in tables.items():
        with (out / name).open("xb") as stream:
            stream.write(payload)
    result = json.dumps(summary, sort_keys=True, indent=2)
    with (out / "summary.json").open("xb") as stream:
        stream.write((result + "\n").encode("ascii"))
    print(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="path to ShortBinaryCodes")
    parser.add_argument("--out", type=Path, required=True, help="new directory outside source")
    args = parser.parse_args()
    try:
        run(args.source, args.out)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()

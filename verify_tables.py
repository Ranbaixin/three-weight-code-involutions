"""Cross-check the finite outputs across the seven sections, without Lean."""
import collections
from math import factorial
from pathlib import Path
import re
import sys


def check(b, message):
    if not b:
        raise ValueError(message)


def verify(directory):
    def lines(name):
        return (directory / (name + ".txt")).read_text(encoding="utf-8").splitlines()

    parents = {}
    for row in lines("all32"):
        m = re.fullmatch(r"e=(3|5) c=([01]) A12,A16,A20=\((\d+), (\d+), (\d+)\) "
                         r"orbit=(\d+) stabilizer=(\d+)", row)
        check(m, "complement row")
        e, c, light, middle, heavy, orbit, stabilizer = map(int, m.groups())
        check((e, c) not in parents, "duplicate representative")
        check(1 + light + middle + heavy == 1024 and orbit * stabilizer == 4960, "orbit size")
        parents[e, c] = (light, middle, heavy, orbit)
    check(len(parents) == 4, "four representatives required")
    for e in (3, 5):
        check(parents[e, 0][3] + parents[e, 1][3] == 1024, "complement count")

    counts = []
    for row in lines("short31"):
        if row.startswith("primal syndrome distance counts "):
            vector = list(map(int, row.split("(")[1].removesuffix(")").split(", ")))
            check(len(vector) == 12 and sum(vector) == 2**21 and vector[-2:] == [31, 1],
                  "length-31 quotient layers")
            counts.append(vector[-3])
    check(sorted(counts) == [10664, 10912], "two length-31 quotients")

    data = lines("layers32")
    check(data[:2] == [f"Parent {e} verified all 2097152 cosets" for e in (3, 5)],
          "parent covering")
    deep = {}
    for row in data[2:]:
        m = re.fullmatch(r"t=(\d+) levels 10,11,12 = (\d+),(\d+),(\d+)", row)
        check(m, "extension row")
        t, l10, l11, l12 = map(int, m.groups())
        check(t not in deep, "duplicate t")
        deep[t] = l10, l11, l12
    check(len(deep) == 10 and deep[272] == (856, 0, 0), "extension control")
    check(sorted(t for t, (_, _, d) in deep.items() if d > 0)
          == [160, 230, 240, 270, 280, 305, 390, 930, 1085], "nine extendible examples")

    geo = lines("geometry32")
    for i, e in enumerate((3, 5)):
        block = geo[16*i:16*i+16]
        check(block[0] == f"exponent {e}, (distance, dimension, count)", "graph exponent")
        check(block[-1] == "common neighbours at distance 2: one 310, two 310",
              "common neighbours")
        profile = collections.Counter()
        for row in block[1:-1]:
            d, r, mult = map(int, row.split())
            check(0 <= d <= 7 and 6 <= r <= 11 and mult > 0, "graph cell")
            profile[d % 2] += mult
        check(profile == {0: 64512, 1: 64512}, "component sizes")
    check(geo[-1] == "compatible pairs 5, flag count 3999744, product 19998720",
          "graph count")

    table = {}
    for row in lines("missed32")[1:]:
        e, i, mark, triples, *values = map(int, row.split())
        a, b, c, d, f, g = values[:6]
        layers = values[6:]
        check((e, i) not in table and len(layers) == 13 and sum(layers) == 2**22,
              "quotient size")
        check((a+b, c+d, f+g) == parents[e, 0][:3], "puncturing spectrum")
        check((mark == 0) == (i == 0) and triples == int(i in (5, 7, 8)), "column")
        check(layers[-1] == int(i == 0), "outer layer")
        table[e, i] = a
    check(len(table) == 20, "representative count")

    support = lines("rebuild32")
    check(len(support) == 23 and support[-2] == "cross-isomorphisms 5",
          "incidence summary")
    groups = collections.defaultdict(list)
    for row in support[1:-2]:
        e, i, a, q, symmetry = map(int, row.split())
        check(table.pop((e, i)) == a, "weight-twelve counts in the two enumerations")
        check(symmetry > 0 and factorial(32) % symmetry == 0, "symmetries")
        groups[q].append((e, i, symmetry))
    check(not table and len(groups) == 19 and groups[10050] == [(3, 2, 5), (5, 2, 5)],
          "the unique collision")
    systems = collections.Counter()
    for q, rows in groups.items():
        _, i, symmetry = rows[0]
        m = 2 if i in (2, 3, 5, 7, 8) else 1
        systems[m] += factorial(32) // symmetry
    check(systems == {1: 994*factorial(32)//155, 2: 1023*factorial(32)//310},
          "labelled systems by reconstruction count")
    check(support[-1] == f"labelled systems {sum(systems.values())}", "labelled systems")
    check(systems[1] + 2*systems[2] == 2017*factorial(32)//155, "labelled codes")

    rows = lines("rank32")
    groups = collections.defaultdict(set)
    for row in rows:
        if row.startswith("e="):
            m = re.fullmatch(r"e=(3|5) c=([01]) k=(\d) r=(\d) A12=(\d+) max-low-index=(\d+)", row)
            check(m, "rank mask row")
            e, c, k, r, a, b = map(int, m.groups())
            check(a <= b < 2**r, "mask range")
            groups[e, c].add((k, r))
    check(set(groups) == set(parents), "rank witnesses for each representative")
    for e in (3, 5):
        check(groups[e, 0] == {(5, 2), (5, 3), (6, 5)}, "puncturable masks")
        check(groups[e, 1] == {(5, 1), (5, 2), (6, 4), (7, 6)}, "full-support masks")
    check([r for r in rows if r.startswith("attainable pairs")] ==
          ["attainable pairs 26", "attainable pairs 29"] * 2, "rank table")
    print("Seven finite output tables agree. Universal coverage and inequalities require the proofs.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]))

"""Additional exact checks for ALL-COLUMNS.md. Python 3.10+, standard library."""
from collections import Counter
from math import prod
from pathlib import Path

root = Path(__file__).resolve().parent / "unrestricted"

def require(ok, label):
    if not ok:
        raise ValueError(label)

def bound(row):
    # Contractions assembled as nine rows of binary masks. Compute rank by XOR basis.
    triples = [tuple(i for i in range(9) if a >> i & 1) for a in row]
    require(all(len(t) == 3 for t in triples), "degree")
    value = 0
    for u in range(512):
        M = [0]*9
        for a,b,c in triples:
            for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                if u >> i & 1:
                    M[j] ^= 1 << k
                    M[k] ^= 1 << j
        basis = {}
        for v in M:
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if v:
                basis[v.bit_length()] = v
        require(len(basis) % 2 == 0, "alternating rank")
        value += 512 >> (len(basis)//2)
    return value

def solve(catalogue, expected):
    selected = {}
    residue = 0
    lines = catalogue.splitlines()
    require(len(lines) == 349, "size")
    for k, line in enumerate(lines):
        i, *row = map(int, line.split())
        require(i == k and row == sorted(set(row)), "index")
        sign_sum = sum(1 - 2*(sum((x & a) == a for a in row) % 2) for x in range(512))
        if sign_sum % 16 != 8:
            continue
        residue += 1
        b = bound(row)
        if b >= 184**2:
            selected[i] = (b, row)
    require(residue == 124, "residue count")
    require(len(selected) == 7, "old threshold")
    for i, (b, row) in selected.items():
        require(" ".join(map(str, [i,b]+row)) in expected.splitlines(), "rank report")
    forced = [(i,b,row) for i,(b,row) in selected.items() if b >= 216**2]
    require(forced == [(151,216**2,[74,161,276])], "higher threshold")
    masks = forced[0][2]
    require(sum(masks) == (masks[0] | masks[1] | masks[2]) == 511, "partition")
    print("349 representatives, 124 residues, 7 at 184, only 151 at 216, none above")

    # Independent comparison with https://langevin.univ-tln.fr/project/cubics/rm-3-9.txt
    weights = {0,64,96,112,120,128,136,144,148,152,156,160,164}
    require(weights.intersection(range(148,-1,-16)) == {148}, "enumerator support")
    stabilizer = 6 * 168**3
    orbit, remainder = divmod(512*prod(512-2**i for i in range(9)), stabilizer)
    require(not remainder and orbit == 12590654537544499200, "orbit mass")
    print("positive set of size 148, affine orbit", orbit)
    blocks = (7,56,448)
    def sign(x):
        return -prod(-1 if x & m == 0 else 1 for m in blocks)
    W = [sum(sign(x)*(-1)**((v & x).bit_count() % 2) for x in range(512)) for v in range(512)]
    require(W[0] == -216 and Counter(W) == {-216:1,72:21,-24:147,8:343}, "Walsh")
    unit = [v for v in range(512) if sum(bool(m & v) for m in blocks)==1]
    translations = [a for a in range(512) if all(W[v]*(-1)**((a & v).bit_count()%2)%32 == 8 for v in unit)]
    require(translations == [0], "translation")
    require(all(sign(x | (y << 3)) == 1 for x in range(1,8) for y in range(1,8)), "mixed zeros")
    # Each border value apart from the double entry is either 0 or 1.
    feasible = []
    for border in range(1 << 14):
        row = [(border >> i) & 1 for i in range(7)]
        col = [(border >> i) & 1 for i in range(7,14)]
        interior = [a+b-2 for a in row for b in col]
        if min(interior) >= 0:
            feasible.append(2+sum(row)+sum(col)+sum(interior))
    require(feasible == [16], "projection")
    print("translation 0, 49 mixed zeros, 16384 borders, only possible total 16 < 48")

if __name__ == "__main__":
    solve((root/"forms.txt").read_text(), (root/"expected.txt").read_text())

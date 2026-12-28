"""Recompute and compare the ten Hit32Check / Hyper32Sample data sets offline."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import re


HIT = tuple(f"Hit32Check{i}" for i in range(4))
SAMPLE = tuple(f"Hyper32Sample{i}" for i in range(6))
CASES = HIT + SAMPLE
SOURCES = CASES + (
    "Sep32Defs", "Orbit32Defs", "Four32", "Hyper32Defs", "Complement32Defs",
    "Odd32Bits", "Odd32Test", "Hit32Words", "Hit32Mask", "Hit32Defs",
    "Hyper32Encoder", "Distribution32", "Distance31", "Hyper32Rep", "Orbit32",
    "Hit32", "Hyper32Values", "Hyper32Catalogue", "Hyper32Edge", "LayersSolution",
)
# SHA-256 of sorted lines "<lowercase SHA-256>  <basename.lean>\n".
SNAPSHOT = "f1232686e506278888fd86bcde590a39b79fcb49de7cbf179f5def74997bbb15"
I = range(32)
ONES = (1 << 32) - 1


def require(ok, what):
    if not ok:
        raise ValueError(what)


def one(text, pattern, what):
    matches = re.findall(pattern, text, re.MULTILINE)
    require(len(matches) == 1, f"{what}: expected one match, found {len(matches)}")
    return matches[0]


def vector(text, name, size):
    raw = one(text, rf"^def {name} : [^:=\n]+:=\s*!\[([^\[\]]+)\]", name)
    values = [" ".join(x.split()) for x in raw.split(",")]
    require(len(values) == size, f"{name}: expected {size} entries")
    return values


def power(x, exponent):
    """Polynomial basis in Sep32Defs, modulus X^5 + X^2 + 1."""
    value = 1
    for _ in range(exponent):
        product = 0
        for bit in range(5):
            if value & (1 << bit):
                product ^= x << bit
        for top in range(8, 4, -1):
            if product & (1 << top):
                product ^= 0b100101 << (top - 5)
        value = product
    return value


def parent(text, exponent):
    name = f"rows{exponent}"
    row = r"!\[[01](?:,[01]){31}\]"
    body = one(text, rf"^def {name} : [^:=\n]+:=\s*!\[({row}(?:,\s*{row}){{10}})\]$", name)
    rows = [r[2:-1] for r in re.findall(row, body)]
    raw = [int(row.replace(",", "")[::-1], 2) for row in rows]
    columns = [x | (power(x, exponent) << 5) for x in I]
    expected = [ONES] + [
        sum(((c >> i) & 1) << j for j, c in enumerate(columns)) for i in range(10)
    ]
    require(raw == expected, f"{name}: matrix differs from the polynomial construction")
    return raw[1:]


def input_definitions(src):
    # Only these four definition modules and pre-table spec fields.
    inputs = {k: src[k] for k in ("Sep32Defs", "Orbit32Defs", "Four32", "Hyper32Defs")}
    for k in SAMPLE:
        header, marker, _ = src[k].partition("private def linear :")
        require(marker, f"{k}: missing table boundary")
        inputs[k] = one(header, r"^((?:private )?def spec : Rows := .+(?:\n    digits .+)*)$", k)
    return inputs


def generators(src):
    """Select rows from the matrices and case definitions only."""
    parents = {f"rows{e}": parent(src["Sep32Defs"], e) for e in (3, 5)}
    hyper = src["Hyper32Defs"]
    points = {"0": [0] * 10}
    for key in ("highOne", "first", "together", "second"):
        text = src["Orbit32Defs"] if key == "highOne" else hyper
        values = vector(text, key, 10)
        require(set(values) <= {"0", "1"}, f"{key}: nonbinary entry")
        points[key] = list(map(int, values))

    basis = {}
    for name, rep in zip(HIT, vector(src["Four32"], "rep", 4)):
        op, matrix, point = rep.split()
        require(op == "shifted" and matrix in parents and point in points, f"{name}: rep")
        basis[name] = [r ^ (t * ONES) for r, t in zip(parents[matrix], points[point])]

    for name, model in zip(SAMPLE[:5], vector(hyper, "model", 5)):
        op, matrix, point, pivot = model.split()
        require(op == "cut" and matrix in parents and point in points, f"{name}: model")
        k = int(pivot)
        require(0 <= k < 10 and points[point][k] == 1, f"{name}: pivot")
        spec = one(src[name], r"^private def spec : Rows := axis (.+)$", name)
        require(spec.split() == [matrix, point, pivot], f"{name}: spec differs from model")
        rows = parents[matrix]
        basis[name] = [
            ONES if i == k else r ^ (points[point][i] * rows[k])
            for i, r in enumerate(rows)
        ]

    edge = vector(src[SAMPLE[5]], "spec", 11)
    require(edge[0] == "0" and all(re.fullmatch(r"digits 0x[0-9a-f]{8}", row)
                                   for row in edge[1:]), "Sample5: malformed input rows")
    basis[SAMPLE[5]] = [int(row.split()[1], 16) for row in edge[1:]]
    return basis


def table(rows):
    values = [0]
    for row in rows:
        values += [v ^ row for v in values]
    require(len(values) == 32 and all(values[i ^ j] == values[i] ^ values[j]
                                      for i in I for j in I), "addTable")
    return values


def packed(values):
    return sum(value << (32 * i) for i, value in enumerate(values))


def tally(masks, n, k, remaining):
    """Hit32Defs.tally, called with all 1,024 cells initially selected."""
    if n == 0 or k == 0:
        return int(k == 0 and remaining == 0)
    return (tally(masks, n - 1, k, remaining)
            + tally(masks, n - 1, k - 1, remaining & masks[n - 1]))


def recompute(rows):
    linear, quadratic = table(rows[:5]), table(rows[5:])
    words = [left ^ right for left in linear for right in quadratic]
    require(len(set(words)) == 1024, "expected 1,024 distinct words")
    weights = Counter(w.bit_count() for w in words)
    masks = [sum(1 << cell for cell, w in enumerate(words)
                 if w.bit_count() == 20 and not (w >> i) & 1) for i in I]

    # Compute an independent missed-set union directly from column parities.
    columns = [sum(((row >> i) & 1) << j for j, row in enumerate(rows)) for i in I]
    missed = set()
    for a in I:
        for b in I:
            selector = a | (b << 5)
            w = sum(((c & selector).bit_count() % 2) << i for i, c in enumerate(columns))
            require(w == words[32 * a + b], f"row expansion at ({a},{b})")
            if w.bit_count() == 20:
                missed.update(combinations([i for i in I if not (w >> i) & 1], 4))
    for i, j, k, l in combinations(I, 4):
        any_miss = bool(masks[i] & masks[j] & masks[k] & masks[l])
        require(any_miss == ((i, j, k, l) in missed), "four-coordinate incidence")
    total = tally(masks, 32, 4, (1 << 1024) - 1)
    require(total == comb(32, 4) - len(missed), "tally disagrees with direct enumeration")
    return {
        "rows": [f"{v:08x}" for v in rows],
        "linear": f"{packed(linear):0256x}",
        "quadratic": f"{packed(quadratic):0256x}",
        "mask": [f"{m:0256x}" for m in masks],
        "words": len(words),
        "zero_positions": columns.count(0),
        "weights": dict(sorted(weights.items())),
        "transversals": total,
    }


# The frozen numbers consist of three shifted 256-bit limbs and a low limb.
LIMB = r"0x([0-9a-f]{64})"
NUMBER = re.compile(r"\(\(" + LIMB + r"<<<768\)\+\(" + LIMB + r"<<<512\)\+\("
                    + LIMB + r"<<<256\)\+" + LIMB + r"\)")


def frozen_numbers(text, field, label):
    kind = "I → ℕ" if field == "mask" else "ℕ"
    raw = one(text, rf"^private def {field} : {kind} :=\n((?: [^\n]*\n)+)", label)
    compact = "".join(raw.split())
    if field == "mask":
        require(compact.startswith("![") and compact.endswith("]"), f"{label}: mask syntax")
        numbers = compact[2:-1].split(",")
        require(len(numbers) == 32, f"{label}: expected 32 masks")
    else:
        numbers = [compact]
    result = []
    for i, value in enumerate(numbers):
        match = NUMBER.fullmatch(value)
        require(match is not None, f"{label}[{i}]: invalid limbs or shifts")
        result.append("".join(match.groups()))
    return result


def compare_case(name, text, data):
    for field in ("linear", "quadratic", "mask"):
        label = f"{name}.{field}"
        got = frozen_numbers(text, field, label)
        expected = data[field] if field == "mask" else [data[field]]
        require(len(got) == len(expected), f"{label}: number of entries")
        for i, (old, new) in enumerate(zip(got, expected)):
            if old != new:
                diff = int(old, 16) ^ int(new, 16)
                bit = (diff & -diff).bit_length() - 1
                a, b = divmod(bit, 32)
                where = f"[{i}] cell ({a},{b})" if field == "mask" else f"[{a}] coordinate {b}"
                raise ValueError(f"{label}{where}: bit {bit} differs")

    rep = name in HIT
    if rep:
        term = rf"\(rep {HIT.index(name)}\)"
    else:
        term = "edge" if name == SAMPLE[5] else rf"\(model {SAMPLE.index(name)}\)"
    answer = one(text, rf"^theorem answer : transversals {term} = ([0-9]+) := by$", name)
    require(int(answer) == data["transversals"], f"{name}: answer")
    weights = data["weights"]
    require(weights[0] == 1 and set(weights) <= {0, 12, 16, 20, 32}, f"{name}: weights")
    require(weights.get(32, 0) == int(not rep), f"{name}: all-ones word")
    if not rep:
        pattern = (rf"^theorem profile : far {term} ∧ Module.finrank B {term} = ([0-9]+) ∧\s*"
                   rf"countAt {term} 12 = ([0-9]+) ∧ countAt {term} 16 = ([0-9]+) ∧ "
                   rf"countAt {term} 20 = ([0-9]+) := by$")
        rank, *freq = map(int, one(text, pattern, name))
        require(rank == 10 and data["words"] == 1 << rank, f"{name}: rank")
        require(freq == [weights[w] for w in (12, 16, 20)], f"{name}: profile")
        if name == SAMPLE[5]:
            require(data["rows"][5] == "ffffffff", f"{name}: sixth generator")


def compare_statistics(src, cases):
    def check_list(module, key, expected):
        values = vector(src[module], key, len(expected))
        require(list(map(int, values)) == expected, f"{module}.{key}: values or order")

    for name, expr in zip(HIT, vector(src["Four32"], "rep", 4)):
        data = cases[name]
        target = one(src[name], r"^  change transversals \((shifted [^)\n]+)\) = _$", name)
        require(target == expr, f"{name}: shifted rows differ from rep")
        pattern = rf"Realizes \({re.escape(expr)}\) ([0-9]+) ([0-9]+) ([0-9]+) ([0-9]+)"
        counts = one(src["Orbit32"], pattern, name)
        values = [data["zero_positions"]] + [data["weights"][w] for w in (12, 16, 20)]
        require(list(map(int, counts)) == values, f"{name}: Orbit32 frequencies")

    order = [f".inl {i}" for i in range(4)] + [f".inr {i}" for i in range(5)]
    require(vector(src["Hyper32Values"], "slot", 9) == order, "Hyper32Values.slot")
    catalogue = [cases[n] for n in HIT + SAMPLE[:5]]
    scores = [d["transversals"] for d in catalogue]
    check_list("Hit32", "labels", scores[:4])
    check_list("Hyper32Values", "score", scores)
    check_list("LayersSolution", "score", scores)
    for key, weight in (("light", 12), ("middle", 16), ("heavy", 20)):
        values = [d["weights"][weight] for d in catalogue]
        for module in ("Hyper32Catalogue", "LayersSolution"):
            check_list(module, key, values)

    edge = cases[SAMPLE[5]]
    require(edge["weights"] == cases[SAMPLE[4]]["weights"], "boundary weight profiles")
    for module in ("Hyper32Edge", "LayersSolution"):
        profile = (r"^def commonProfile \(C : Space 32\) : Prop :=\s*"
                   r"Module.finrank (?:B|\(ZMod 2\)) C = ([0-9]+) ∧ ExtendedAllowed C ∧\s*"
                   r"countAt C 12 = ([0-9]+) ∧ countAt C 16 = ([0-9]+) ∧ countAt C 20 = ([0-9]+)")
        declared = list(map(int, one(src[module], profile, module)))
        expected = [10] + [edge["weights"][k] for k in (12, 16, 20)]
        require(declared == expected, f"{module}: common profile")
        pair = one(src[module], r"transversals C = ([0-9]+) ∧ transversals E = ([0-9]+)", module)
        require(list(map(int, pair)) == [scores[-1], edge["transversals"]], f"{module}: boundary")


def verify(raw):
    src = {name: raw[name].decode("utf-8") for name in SOURCES}
    rows = generators(input_definitions(src))
    cases = {name: recompute(rows[name]) for name in CASES}
    for name, data in cases.items():
        compare_case(name, src[name], data)
    compare_statistics(src, cases)

    # Bind unparsed context as well as all explicitly compared data.
    hashes = {f"{name}.lean": sha256(raw[name]).hexdigest() for name in SOURCES}
    manifest = "".join(f"{hashes[k]}  {k}\n" for k in sorted(hashes))
    digest = sha256(manifest.encode("ascii")).hexdigest()
    require(digest == SNAPSHOT, f"source snapshot mismatch: {digest}")
    return {"source_sha256": hashes, "snapshot_sha256": digest, "cases": cases}


def run(source, out):
    require(source.is_dir(), "expected a ShortBinaryCodes directory")
    require(not out.exists() and not out.is_symlink(), "output path already exists")
    require(out.parent.is_dir(), "missing output parent directory")
    require(not out.resolve().is_relative_to(source.resolve()), "output must be outside the source")
    raw = {}
    for name in SOURCES:
        path = source / f"{name}.lean"
        require(path.is_file() and not path.is_symlink(), f"{name}: expected a regular file")
        require(path.stat().st_size <= 65536, f"{name}: unexpected file size")
        raw[name] = path.read_bytes()

    data = verify(raw)
    payload = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode("ascii")
    out.mkdir(mode=0o700)
    with (out / "samples.json").open("xb") as stream:
        stream.write(payload)
    return {"cases": len(data["cases"]), "samples.json": sha256(payload).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("source", type=Path, help="path to ShortBinaryCodes")
    parser.add_argument("--out", type=Path, required=True, help="new output directory")
    args = parser.parse_args()
    try:
        print(json.dumps(run(args.source, args.out), sort_keys=True))
    except (OSError, ValueError, RuntimeError) as exc:
        parser.exit(1, f"samples: {exc}\n")

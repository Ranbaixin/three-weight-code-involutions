#!/usr/bin/env python3
"""Rebuild the data in the twenty Rebuild32Q2Check modules. Python 3.10+, offline."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import re
import sys


CASES = {(e, i): f"Rebuild32Q2Check{e}{i}" for e in (3, 5) for i in range(10)}
SOURCES = sorted(list(CASES.values()) + """
    Sep32Defs Orbit32Defs Mark32Bits Mark32Normal Mark32Orbit Mark32Classes
    Pin32LiftBits Odd32Bits Odd32Test Hit32Words Rebuild32Q2Bits
    Rebuild32Invariant Rebuild32Four
""".split())
# SHA-256 of the sorted, LF-terminated per-file list. No repository commit is required.
INPUTS_SHA256 = "be9b5b4cd3678d9ca539a8600aec099f2188bf08c69733262e9db6cd1d9cc5ee"


class Mismatch(ValueError):
    pass


def require(test, message):
    if not test:
        raise Mismatch(message)


def read_sources(directory):
    require(directory.is_dir() and not directory.is_symlink(), "expected a source directory")
    names = {p.stem for p in directory.glob("Rebuild32Q2Check*.lean")}
    require(names == set(CASES.values()), "missing or extra check module")
    files = {}
    for name in SOURCES:
        path = directory / (name + ".lean")
        require(not path.is_symlink() and path.is_file() and path.stat().st_size < 65536,
                f"{name}: expected a small regular file")
        files[name] = path.read_bytes()
    return files


def match_one(pattern, text, label):
    hits = re.findall(pattern, text, flags=re.MULTILINE)
    require(len(hits) == 1, f"{label}: expected exactly one match")
    return hits[0]


def power(x, exponent):
    """Coefficient bits in increasing order, modulo X^5 + X^2 + 1."""
    y = 1
    for _ in range(exponent):
        acc, a = 0, y
        for j in range(5):
            if x & (1 << j):
                acc ^= a
            a <<= 1
            if a & 32:
                a ^= 0b100101
        y = acc
    return y


def inputs(matrices, samples):
    """Parse only the two bases and the ten column choices."""
    bases = {}
    for e in (3, 5):
        literal = match_one(rf"^def rows{e} [^\n]*:=\s*(!\[[!01,\[\]\s]+\]\])$",
                            matrices, f"rows{e}")
        matrix = json.loads(literal.replace("![", "["))
        require(len(matrix) == 11 and all(len(r) == 32 for r in matrix)
                and matrix[0] == [1] * 32, f"rows{e}: shape or constant row")
        rows = [sum(bit << x for x, bit in enumerate(row)) for row in matrix[1:]]
        columns = [x | (power(x, e) << 5) for x in range(32)]
        for i, row in enumerate(rows):
            expected = sum(((col >> i) & 1) << x for x, col in enumerate(columns))
            require(row == expected, f"rows{e}: coefficient row {i}")
        bases[e] = rows, columns
    marks = match_one(r"^def sample [^\n]*:=\s*!\[([0-9(),]+)\]$", samples, "sample")
    require(re.fullmatch(r"\(\d+,\d+\)(?:,\(\d+,\d+\)){9}", marks), "sample: shape")
    pairs = [(int(u), int(v)) for u, v in re.findall(r"\((\d+),(\d+)\)", marks)]
    require(len(set(pairs)) == 10 and all(max(p) < 32 for p in pairs), "sample: labels")
    return bases, pairs


def block(rows):
    table = [0]
    for row in rows:
        table += [x ^ row for x in table]
    return table


def limbs(n):
    """High limb first, exactly 64 hex digits per retained 256-bit limb."""
    require(0 <= n < 1 << 1024, "integer exceeds 1024 bits")
    if n == 0:
        return ["0x0"]
    return [f"0x{(n >> shift) & ((1 << 256) - 1):064x}"
            for shift in range((n.bit_length() - 1) // 256 * 256, -1, -256)]


def pack(words):
    return limbs(sum(word << (32 * i) for i, word in enumerate(words)))


def calculate(base, pair):
    """Derive both tables, all masks and the answer without any check-module data."""
    unmarked, labels = base
    u, v = pair
    col = u | (v << 5)
    rows = [row | ((col >> i) & 1) for i, row in enumerate(unmarked)]
    columns = [col] + labels[1:]
    linear, quadratic = block(rows[:5]), block(rows[5:])
    masks = [0] * 32
    seen = set()
    votes = Counter()
    supports = 0
    for a, left in enumerate(linear):
        for b, right in enumerate(quadratic):
            word = left ^ right
            # Separate check: evaluate the column labels directly, with a in the low bits.
            msg = a | (b << 5)
            direct = sum(((msg & c).bit_count() & 1) << i for i, c in enumerate(columns))
            require(word == direct and word not in seen, "unexpected generator order or rank")
            seen.add(word)
            require(msg == 0 or word.bit_count() >= 12, "unexpected low weight")
            if word.bit_count() != 12:
                continue
            supports += 1
            cell = 32 * a + b
            for i in range(32):
                if word & (1 << i):
                    masks[i] |= 1 << cell
            occupied = (i for i in range(32) if direct & (1 << i))
            votes.update(combinations(occupied, 4))

    answer = 0
    for points in combinations(range(32), 4):
        i, j, k, l = points
        count = (masks[i] & masks[j] & masks[k] & masks[l]).bit_count()
        require(count == votes[points], "intersection and direct incidence counts differ")
        answer += count == 2
    return {"column": list(pair), "rows": [f"0x{x:08x}" for x in rows],
            "linear": pack(linear), "quadratic": pack(quadratic),
            "mask": [limbs(m) for m in masks], "answer": answer,
            "weight12": supports, "missed": [i for i, m in enumerate(masks) if m == 0]}


def decode_limb_list(expression, label):
    """Read the limited nonnegative literal syntax in the frozen files, never eval it."""
    s = "".join(expression.split())
    if s == "0x0":
        return [s]
    require(re.fullmatch(r"\((?:\(0x[0-9a-f]{64}<<<[0-9]{3}\)\+){1,3}0x[0-9a-f]{64}\)", s),
            f"{label}: unsupported numeral")
    blocks = re.findall(r"0x[0-9a-f]{64}", s)
    shifts = [int(x) for x in re.findall(r"<<<([0-9]{3})", s)]
    require(shifts == list(range((len(blocks) - 1) * 256, 0, -256)) and int(blocks[0], 16),
            f"{label}: noncanonical limb offsets or leading zero")
    return blocks


def observed(name, text, e, i):
    flag = "true" if e == 5 else "false"
    reps = re.findall(r"Mark32\.rep \((true|false),([0-9]+)\)", text)
    rows = re.findall(r"Mark32\.rows (true|false)", text)
    tags = re.findall(r"Mark32\.sample ([0-9]+)", text)
    require(reps == [(flag, str(i))] and rows == [flag] * 3 and tags == [str(i)] * 3,
            f"{name}: representative mismatch")

    def body(field):
        return match_one(rf"^def {field} [^\n]*:=\n((?: +[^\n]+\n)+)", text,
                         f"{name}.{field}").strip()

    vector = body("mask")
    require(vector.startswith("![") and vector.endswith("]"), f"{name}.mask: syntax")
    parts = vector[2:-1].split(",")
    require(len(parts) == 32, f"{name}.mask: length")
    answer = match_one(r"^theorem answer : tally mask 32 4 \(2 \^ 1024 - 1\) = (\d+) :=",
                       text, f"{name}.answer")
    return {"linear": decode_limb_list(body("linear"), name + ".linear"),
            "quadratic": decode_limb_list(body("quadratic"), name + ".quadratic"),
            "mask": [decode_limb_list(part, f"{name}.mask[{k}]") for k, part in enumerate(parts)],
            "answer": int(answer)}


def lookup(text):
    result = {}
    for e, prefix in [(3, "else"), (5, r"if x\.1 then")]:
        row = match_one(rf"^  {prefix} !\[([0-9,]+)\] x\.2$", text, "Rebuild32Four.value")
        result[e] = list(map(int, row.split(",")))
        require(len(result[e]) == 10, "Rebuild32Four.value: length")
    return result


def compare(name, computed, recorded, value):
    for key in ("linear", "quadratic"):
        require(computed[key] == recorded[key], f"{name}.{key}: packed data differ")
    for i, mask in enumerate(computed["mask"]):
        require(mask == recorded["mask"][i], f"{name}.mask[{i}]: packed data differ")
    require(computed["answer"] == recorded["answer"], f"{name}.answer: count differs")
    require(computed["answer"] == value, f"Rebuild32Four.value: count differs for {name}")


def compute(files):
    bases, marks = inputs(files["Sep32Defs"].decode(), files["Mark32Normal"].decode())
    cases = {name: calculate(bases[e], marks[i]) for (e, i), name in CASES.items()}
    values = lookup(files["Rebuild32Four"].decode())
    for (e, i), name in CASES.items():
        compare(name, cases[name], observed(name, files[name].decode(), e, i), values[e][i])

    index = "".join(f"{sha256(files[name]).hexdigest()}  {name}.lean\n" for name in SOURCES)
    require(sha256(index.encode()).hexdigest() == INPUTS_SHA256, "source fingerprint mismatch")
    return cases, index


def reports(cases, index):
    summary = ["module\texponent\tmark\tu\tv\tweight12\tmissed\tanswer"]
    for (e, i), name in CASES.items():
        case = cases[name]
        missed = ",".join(map(str, case["missed"]))
        row = [name, e, i, *case["column"], case["weight12"], missed, case["answer"]]
        summary.append("\t".join(map(str, row)))

    encodings = [v for case in cases.values()
                 for v in [case["linear"], case["quadratic"], *case["mask"]]]
    n = len(cases)
    stats = {"modules": n, "tables": 2 * n, "table_entries": 64 * n,
             "masks": 32 * n, "words": 1024 * n, "four_sets": comb(32, 4) * n,
             "packed_values_by_literal_count": dict(sorted(Counter(len(v) for v in encodings).items())),
             "counts": n, "distinct_counts": len({x["answer"] for x in cases.values()})}
    value = {flag: [cases[CASES[e, i]]["answer"] for i in range(10)]
             for flag, e in [("false", 3), ("true", 5)]}
    report = {"cases": cases, "value": value, "stats": stats}
    return {"rebuild.json": (json.dumps(report, indent=2, sort_keys=True) + "\n").encode(),
            "counts.tsv": ("\n".join(summary) + "\n").encode(), "inputs.sha256": index.encode()}


def self_test(files, cases):
    """Challenge the comparators in memory, independently of source fingerprints."""
    name = CASES[3, 0]
    text = files[name].decode()
    saved = observed(name, text, 3, 0)
    answer = cases[name]["answer"]
    rejected = []

    def refuse(label, function, *args):
        try:
            function(*args)
        except Mismatch as exc:
            require(label in str(exc), f"unexpected rejection for {label}")
            rejected.append(label)
        else:
            raise Mismatch(f"mutation accepted for {label}")

    for key in ("linear", "quadratic"):
        bad = saved[key].copy()
        bad[-1] = f"0x{int(bad[-1], 16) ^ 1:064x}"
        refuse("." + key, compare, name, cases[name], {**saved, key: bad}, answer)
    masks = saved["mask"].copy()
    masks[0], masks[1] = masks[1], masks[0]  # permutation leaves the final count unchanged
    refuse(".mask[0]", compare, name, cases[name], {**saved, "mask": masks}, answer)
    masks = saved["mask"].copy()
    masks[1] = masks[1].copy()
    masks[1][-1] = f"0x{int(masks[1][-1], 16) ^ 1:064x}"
    refuse(".mask[1]", compare, name, cases[name], {**saved, "mask": masks}, answer)
    refuse(".answer", compare, name, cases[name], {**saved, "answer": answer + 1}, answer)
    refuse("Rebuild32Four.value", compare, name, cases[name], saved, answer + 1)
    refuse("representative", observed, name, text, 3, 1)
    numeral = match_one(r"^def linear [^\n]*:=\n((?: +[^\n]+\n)+)", text, "linear")
    refuse("noncanonical", decode_limb_list, numeral.replace("768)", "512)", 1), name)
    refuse("unsupported numeral", decode_limb_list, numeral.strip()[:-1], name)
    refuse("exceeds 1024", limbs, 1 << 1024)
    print(f"OK: {len(rejected)} rejected mutations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="LeanPool/ShortBinaryCodes directory")
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--out", type=Path, help="new output directory outside the source")
    action.add_argument("--self-test", action="store_true", help="verify and run negative tests in memory")
    opts = parser.parse_args()
    dest = opts.out
    if dest is not None:
        require(not dest.is_symlink() and not dest.exists(), "output already exists")
        require(dest.parent.is_dir() and not dest.resolve().is_relative_to(opts.source.resolve()),
                "use an existing parent outside the source directory")
    files = read_sources(opts.source)
    cases, index = compute(files)
    if opts.self_test:
        self_test(files, cases)
        return
    data = reports(cases, index)
    dest.mkdir(mode=0o700)
    for name, content in data.items():
        with (dest / name).open("xb") as stream:
            stream.write(content)
    print(f"OK: {len(cases)} modules, {len(cases) * 32} masks, both count tables")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, RecursionError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(2)

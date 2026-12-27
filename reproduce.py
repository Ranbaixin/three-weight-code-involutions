"""Run in a pinned lake environment with Python 3.10+. No network or code generation service."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = [
    "IntegralWalshDefs",
    "SimplexSpin",
    "SimplexTrace",
    "SimplexClique",
    "FinitePalette",
    "SimplexPalette",
    "SimplexPeak",
    "SimplexDistance",
    "SimplexSupport",
    "SimplexFar",
    "SimplexTop",
    "SimplexFlips",
    "SimplexFlipGeometry",
    "SimplexFlipRank",
    "SimplexFifteenDetect",
    "SimplexFifteenRooms",
    "SimplexFifteenSavings",
    "SimplexFifteenPigeon",
    "SimplexRepeat",
    "SimplexCode",
    "SimplexConvolve",
    "SimplexCubic",
    "SimplexCharge",
    "SimplexFifteenTrace",
    "SimplexFifteenPeak",
    "SimplexSpread",
    "SimplexFifteenExclude",
    "SimplexLinear",
    "SimplexFlipBoundary",
    "SimplexFlipUniqueness",
    "SimplexCosetMasks",
    "SimplexCosetIndex",
    "SimplexCosetIncidence",
    "SimplexCosetHyperplane",
    "SimplexCosetCodimTwo",
    "SimplexCosetCount",
    "SimplexCosetIntrinsic",
    "SimplexCosetPunctures",
    "SimplexCosetWitness",
    "SimplexCosetCanonical",
    "SimplexCosetSpectrum",
    "SimplexFifteenPrefix",
    "SimplexFifteenProjective",
    "Solution",
]
NAMES = ["exact_counts", "check_spectrum"]
ROOTS = ["PuncturedSimplex." + s for s in NAMES]
PROOFS = ["ThreeWeight.General.IntegralWalsh.Fifteen.all_lengths",
          "ThreeWeight.General.IntegralWalsh.Farthest.spectrum_iff"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHANGES = [
    [
        ["15 ≤ r", "14 ≤ r"],
        ["k ≤ r", "k ≤ r+1"],
        ["2^r-k", "2^r-(k+1)"],
        ["N/2-k", "N/2-(k+1)"],
        ["1+5*", "1+4*"],
        ["1+3*", "1+4*"],
        ["h=r-2", "h=r-3"],
        ["W.card = N*m", "W.card = N*(m+1)"],
    ],
    [
        ["15 ≤ r", "14 ≤ r"],
        ["r-1", "r-2"],
        ["2^r/2-r) = m", "2^r/2-r) = m+1"],
        ["1 + 5 *", "1 + 6 *"],
        ["1 + 3 *", "1 + 2 *"],
    ],
]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def manifest():
    entries = {}
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        fp, name = line.split("  ", 1)
        require(name == Path(name).name and name not in entries, "bad manifest")
        path = HERE / name
        require(not path.is_symlink() and sha256(path.read_bytes()).hexdigest() == fp, name)
        entries[name] = fp
    expected = {m + ".lean" for m in MODULES} | {
        "DualIndex.lean", "Challenge.lean", "README.md", "LICENSE", "comparator.json", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain", "reproduce.py"}
    require(entries.keys() == expected, "manifest scope")
    cfg = json.loads((HERE / "comparator.json").read_text())
    require(cfg["theorem_names"] == ROOTS and set(cfg["permitted_axioms"]) == ALLOWED,
            "unexpected comparator targets")
    require((cfg["solution_module"], cfg["challenge_module"]) == ("Solution", "Challenge"),
            "unexpected module")


def controls():
    """Direct applications at the original types and after single signature changes."""
    text = (HERE / "Challenge.lean").read_text()
    specs = re.findall(r"theorem (\w+) (.+?) := by\n  sorry", text, re.S)
    require([n for n, _ in specs] == NAMES, "challenge structure")
    args = ["C nz inj rank hr hk few length", "r m rank hr"]
    rows = {}
    source = "import Solution\nopen Finset\nopen scoped Classical\n"
    good = bad = source
    for j, (name, spec) in enumerate(specs):
        start = "variable {I" if not j else "variable {V"
        line = next(l for l in text.split("namespace PuncturedSimplex\n")[1].splitlines()
                    if l.startswith(start))
        if j:
            line = "\nopen PuncturedSimplex\n" + line
        good += line + "\n"
        bad += line + "\n"
        head = "\nset_option maxHeartbeats " + ("40000" if j else "2500000") + " in\nexample "
        rhs = " :=\n  PuncturedSimplex." + name + " " + args[j] + "\n"
        for old, new in CHANGES[j]:
            require(spec.count(old) == 1, old)
            good += head + spec + rhs
            bad += head + spec.replace(old, new) + rhs
            error = ("Application type mismatch: The argument\n"
                     if old in {"15 ≤ r", "k ≤ r", "2^r-k"} else "Type mismatch\n")
            rows[bad.count("\n")] = (name, error)
    require(len(rows) == 13, "mutation count")
    return good, bad, rows


def audit(text):
    reports = {}
    for line in text.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(m and m[1] not in reports, line)
        reports[m[1]] = set(m[2].split(", "))
        require(reports[m[1]] <= ALLOWED, line)
    require(reports.keys() == set(ROOTS + PROOFS), "incomplete axiom reports")


def mismatches(log, rows):
    errors = [json.loads(line) for line in log.splitlines() if line]
    require(Counter(e["pos"]["line"] for e in errors) == Counter(rows.keys()),
            "diagnostics outside the thirteen altered signatures")
    for e in errors:
        line = e["pos"]["line"]
        msg = e["data"]
        require(e["severity"] == "error" and msg.startswith(rows[line][1])
                and re.search(r"\b(?:PuncturedSimplex\.)?" + rows[line][0] + r"\b", msg)
                and "expected to have type" in msg, msg)


def replay(out):
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + env.get("LEAN_PATH", "")
    env["LEAN_NUM_THREADS"] = "1"

    def run(*args, text=None, status=0):
        p = subprocess.run(args, cwd=HERE, env=env, text=True, input=text,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        require(p.returncode == status, f"{args} returned {p.returncode}\n{p.stdout}")
        return p.stdout

    require("eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in run("lean", "--version"),
            "use the Lean commit pinned by lean-toolchain")
    lean = ("lean", "-j1", "-DwarningAsError=true")
    for module in MODULES:
        print("building", module, flush=True)
        run(*lean, "-o", str(out / (module + ".olean")), module + ".lean")
    kernel = run("leanchecker", "--verbose", *MODULES)
    for m in MODULES:
        require("replaying " + m in kernel.splitlines(), m)
    print("replayed all 44 solution modules")
    run(*lean, "-o", str(out / "DualIndex.olean"), "DualIndex.lean")
    index = run("leanchecker", "--verbose", "DualIndex")
    require("replaying DualIndex" in index.splitlines(), "dual index")
    challenge = run("lean", "-j1", "Challenge.lean")
    warnings = [s for s in challenge.splitlines() if "warning:" in s]
    require(len(warnings) == 2 and all("sorry" in line for line in warnings), challenge)
    report = run(*lean, "--stdin", text="import Solution\n" +
                 "".join("#print axioms " + s + "\n" for s in ROOTS + PROOFS))
    audit(report)
    print(report, end="")
    positive, negative, rows = controls()
    require(not run(*lean, "--stdin", text=positive).strip(), "positive controls")
    mismatches(run("lean", "-j1", "--json", "--stdin", text=negative, status=1), rows)
    print("13 original types accepted and 13 changed types rejected")


def main():
    manifest()
    with tempfile.TemporaryDirectory(prefix="replay-", dir=HERE) as temp:
        replay(Path(temp))
    manifest()


if __name__ == "__main__":
    main()

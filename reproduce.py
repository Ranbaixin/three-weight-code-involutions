"""Run in a pinned lake environment with Python 3.10+. No network or code generation service."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = "CodeSpec Moments Energy Pointwise Plane Puncture Vocabulary Solution".split()
NAMES = ["oneLabel", "fourLabels", "punctureTable"]
ROOTS = ["Tests48." + s for s in NAMES]
PROOFS = ["ThreeWeight.PairEnergy.pointwise", "ThreeWeight.PairEnergy.plane_bound",
          "Puncture.best"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHANGES = [
    [(" - 8", " - 7"), ("≤ 16", "≤ 15"), ("≤ 16", "≤ 17")],
    [("≤ 25", "≤ 24"), ("≤ 25", "≤ 26"), (" + b)", " + a)")],
    [("≤ 3", "≤ 4"), (" 12)", " 13)"), ("} 9", "} 8"), ("admissible 5", "admissible 6")],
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
        "Challenge.lean", "README.md", "LICENSE", "comparator.json", "lakefile.toml",
        "lake-manifest.json", "lean-toolchain", "verify.py", "reproduce.py"}
    require(entries.keys() == expected, "manifest scope")
    cfg = json.loads((HERE / "comparator.json").read_text())
    require(cfg["theorem_names"] == ROOTS and set(cfg["permitted_axioms"]) == ALLOWED,
            "unexpected comparator targets")
    require((cfg["solution_module"], cfg["challenge_module"]) == ("Solution", "Challenge"),
            "unexpected module")


def controls():
    """Specialize every example directly from the challenge, retaining its binders."""
    text = (HERE / "Challenge.lean").read_text()
    specs = re.findall(r"theorem (\w+) (.+?) := by sorry", text, re.S)
    require([n for n, _ in specs] == NAMES and text.count("sorry") == 3, "challenge arity")
    pos = ["import Solution", "open ThreeWeight Scope", "open scoped Classical", ""]
    neg = pos.copy()
    rows = {}
    for (name, spec), args, edits in zip(specs, [" C a d h ha", " C a b d h ha hb hne", ""],
                                         CHANGES, strict=True):
        cut = spec.index(" :\n") if args else 0
        params, result = spec[:cut], spec[cut:]
        rhs = " :=\n  Tests48." + name + args
        for old, new in edits:
            require(result.count(old) == 1, old)
            pos.append("example " + spec + rhs)
            neg.append("example " + params + result.replace(old, new) + rhs)
            rows[len("\n".join(neg).splitlines())] = name
    require(len(rows) == 10, "mutation count")
    return "\n".join(pos) + "\n", "\n".join(neg) + "\n", rows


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
            "diagnostics outside the ten altered conclusions")
    for e in errors:
        line = e["pos"]["line"]
        msg = e["data"]
        require(e["severity"] == "error" and msg.startswith("Type mismatch")
                and re.search(r"\b(?:Tests48\.)?" + rows[line] + r"\b", msg)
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
    print("replayed all eight solution modules")
    challenge = run("lean", "-j1", "Challenge.lean")
    warnings = [s for s in challenge.splitlines() if "warning:" in s]
    require(len(warnings) == 3 and all("sorry" in line for line in warnings), challenge)
    report = run(*lean, "--stdin", text="import Solution\n" +
                 "".join("#print axioms " + s + "\n" for s in ROOTS + PROOFS))
    audit(report)
    print(report, end="")
    positive, negative, rows = controls()
    require(not run(*lean, "--stdin", text=positive).strip(), "positive controls")
    mismatches(run("lean", "-j1", "--json", "--stdin", text=negative, status=1), rows)
    print("10 original types accepted and 10 changed types rejected")


def main():
    manifest()
    subprocess.run([sys.executable, "-I", str(HERE / "verify.py")], check=True)
    with tempfile.TemporaryDirectory(prefix="replay-", dir=HERE) as temp:
        replay(Path(temp))
    manifest()


if __name__ == "__main__":
    main()

"""Audit new roots and require specific type errors for false variants."""

import json
import re
import subprocess
from pathlib import Path

target = json.loads(Path("target.json").read_text())
prologue = """import Arbitrary
open ThreeWeight ThreeWeight.Bias
open scoped Classical
open ThreeWeight.Unrestricted ThreeWeight.Unrestricted.Joint ThreeWeight.Unrestricted.Joint.Check
"""


def check(src, name=None):
    p = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--stdin"],
        input=prologue + src + "\n",
        text=True,
        capture_output=True,
        timeout=180,
    )
    msg = p.stdout + p.stderr
    if name:
        Path(name + ".log").write_text(msg)
        if p.returncode != 1 or "type mismatch" not in msg.lower():
            raise RuntimeError(msg[:900])
        print("rejected", name, flush=True)
    elif p.returncode:
        raise RuntimeError(msg[:900])
    return msg


text = check("".join("#print axioms " + n + "\n" for n in target["theorems"]))
print(text, flush=True)
audit = {}
for n in target["theorems"]:
    found = re.findall(
        "^'" + re.escape(n) + r"' depends on axioms:\s*\[([^\]]+)\]$", text, re.M
    )
    if (
        not found
        and text.splitlines().count("'" + n + "' does not depend on any axioms") == 1
    ):
        audit[n] = []
        continue
    if len(found) != 1 or set(found[0].split(", ")) - {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }:
        raise RuntimeError("missing or unexpected axioms " + n)
    audit[n] = found[0].split(", ")
Path("audit.json").write_text(json.dumps(audit, indent=2) + "\n")
exact = """example : IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧
    Module.finrank (ZMod 2) C = k} 8 := maximum_arbitrary_columns"""
rank = """example (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v)) (t : ∑ x, g x = -184) :
  ∃ u : V, u ≠ 0 ∧ ac g u = 256 ∧ Fintype.card (rad (diff g u)) = 128 :=
  rank_two_exists g s q t"""
check(
    exact
    + "\n"
    + rank
    + """
example : NoColumns := no_columns
example : ¬∃ A : Generator, Lift model A := model_excluded
example : ∀ g, Spectrum g → Covered g := spectrum_covered
example (C : Code) (hw : AllowedWeights C) : Module.finrank (ZMod 2) C ≤ 8 :=
  arbitrary_dimension_bound C hw
example (C : Code) (d : Module.finrank (ZMod 2) C = 9) (hw : AllowedWeights C) :
    FiniteInstance := Repeat.reduction C d hw
example : IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ RealizesThree C ∧
    Module.finrank (ZMod 2) C = k} 8 := maximum_arbitrary_three
"""
)
check(exact.replace("} 8", "} 7"), "too_low")
check(exact.replace("} 8", "} 9"), "too_high")
check(exact.replace("AllowedWeights C ∧", ""), "missing_weights")
check(
    exact.replace("maximum_arbitrary_columns", "projective_eight"),
    "hidden_projectivity",
)
check("example : Coverage := spectrum_covered", "false_coverage")
check(
    "example (g : V → ℤ) : ¬ ∃ A : Generator, Lift g A := model_excluded", "wrong_model"
)
check("example : Impossible 1 := two_impossible", "wrong_origin")
check(rank.replace("= 256", "= 255"), "wrong_bias")
check(rank.replace("= 128", "= 32"), "wrong_radical")
check(rank.replace("-184", "-192"), "wrong_total")
check("example : Coverage := coverage_of_rank_two", "lost_classification")
check("""
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def examplePacket : Packet :=
  ⟨[0,6],[9,16,22,27,42,56],[7,31,32,38,43,51],[5,12,20,24,36,39]⟩
example : verify (-1) ⟨examplePacket,.done ⟨[(6,6),(0,6),(1,6),(0,1)],[],[]⟩⟩ = true := by decide +kernel
example : verify (-1) ⟨examplePacket,.done ⟨[],[],[]⟩⟩ = false := by decide +kernel
example : verify (-1) ⟨examplePacket,.fork 0 []⟩ = false := by decide +kernel
example : complete .empty = false := by decide +kernel
""")
print("rejected corrupt_row", flush=True)

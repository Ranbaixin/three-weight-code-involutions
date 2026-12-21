"""Direct sharp application signature, independent of the named abbreviations."""

import json
import re
import subprocess
from pathlib import Path

roots = json.loads(Path("target.json").read_text())["theorems"]
test = """abbrev C48 := Submodule (ZMod 2) (Fin 48 → ZMod 2)
def w (x : Fin 48 → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card
example : IsGreatest {k : ℕ | ∃ C : C48, (1 : Fin 48 → ZMod 2) ∈ C ∧
    (∀ x ∈ C, x ≠ 0 → 20 ≤ w x ∧ 4 ∣ w x) ∧ Module.finrank (ZMod 2) C = k} 9 :=
  maximum_self_complementary_arbitrary
"""


def check(src, label=None):
    p = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--stdin"],
        input="import SelfSharp\nopen ThreeWeight\n" + src,
        text=True,
        capture_output=True,
        timeout=80,
    )
    output = p.stdout + p.stderr
    if label is None:
        if p.returncode:
            raise ValueError(output[:900])
        return output
    Path(label + ".log").write_text(output)
    if p.returncode != 1 or "type mismatch" not in output.lower():
        raise ValueError(output[:900])
    print("rejected", label, flush=True)


text = check(test + "".join("#print axioms " + n + "\n" for n in roots))
print(text, flush=True)
out = {}
for r in roots:
    m = re.findall(
        "^'" + re.escape(r) + r"' depends on axioms:\s*\[([^\]]+)\]$", text, re.M
    )
    if len(m) != 1 or set(m[0].split(", ")) - {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }:
        raise ValueError(r)
    out[r] = m[0].split(", ")
Path("audit.json").write_text(json.dumps(out, indent=2) + "\n")
check(test.replace("} 9 :=", "} 10 :="), "dimension")
check(test.replace("(1 : Fin 48 → ZMod 2) ∈ C ∧", ""), "complement")
check(test.replace(" ∧ 4 ∣ w x", ""), "divisible")

"""Local interface checks for the four-class theorem."""

import json
import re
import subprocess
from pathlib import Path

target = json.loads(Path("target.json").read_text())
prologue = """import ExactFour
open ThreeWeight.Bias ThreeWeight.Unrestricted
open scoped Classical
"""


def lean(src, test=None):
    p = subprocess.run(
        ["lean", "-j1", "-DwarningAsError=true", "--stdin"],
        input=prologue + src + "\n",
        text=True,
        capture_output=True,
        timeout=90,
    )
    text = p.stdout + p.stderr
    if test is None:
        if p.returncode:
            raise RuntimeError(text[:1400])
        return text
    Path(test + ".log").write_text(text)
    if p.returncode != 1 or "type mismatch" not in text.lower():
        raise RuntimeError(text[:1400])
    print("rejected", test, flush=True)


roots = target["theorems"]
text = lean("".join("#print axioms " + r + "\n" for r in roots))
print(text, flush=True)
audit = {}
for root in roots:
    prefix = "'" + root + "' "
    if text.splitlines().count(prefix + "does not depend on any axioms") == 1:
        audit[root] = []
        continue
    matches = re.findall(
        "^" + re.escape(prefix) + r"depends on axioms:\s*\[([^\]]+)\]$", text, re.M
    )
    if len(matches) != 1 or set(matches[0].split(", ")) - {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }:
        raise RuntimeError("missing or unexpected axioms " + root)
    audit[root] = matches[0].split(", ")
Path("audit.json").write_text(json.dumps(audit, indent=2) + "\n")
exact = """example :
    Four.catalog.card=4 ∧
    (∀ i ∈ Four.catalog, IsSign (representative i) ∧
      (∀ u, IsQuad (diff (representative i) u)) ∧ ∑ x, representative i x = -184) ∧
    ∀ g : V → ℤ, (IsSign g ∧ (∀ u, IsQuad (diff g u)) ∧ ∑ x, g x = -184) →
      ∃! i, i ∈ Four.catalog ∧ ∃ (e : V ≃ₗ[ZMod 2] V) (a : V),
        ∀ x, g (e (x+a))=representative i x :=
  Four.exact_classification
"""
lean(exact + "\nexample : Coverage := Four.coverage")
lean(exact.replace("card=4", "card=5"), "false_card")
lean(exact.replace("g x = -184", "g x = -176"), "wrong_mass")
lean(exact.replace("e (x+a)", "e x"), "linear_only")
lean(
    """example (g : V → ℤ) (s : IsSign g) (q : ∀ v, IsQuad (diff g v))
    (h : ∑ v, g v = -184) :
    ∃ (i : Fin 8) (e : V ≃ₗ[ZMod 2] V) (a : V), i=0 ∧
      ∀ x, g (e (x+a)) = representative i x := Four.four_covered g s q h
""",
    "one_class",
)
lean("example : Four.score (representative 1)=342 := Four.score1", "wrong_score")

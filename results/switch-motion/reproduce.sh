#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build AllMinima
lake env leanchecker --verbose Switch
lake env leanchecker --verbose CosetMotion
lake env leanchecker --verbose Correlation
lake env leanchecker --verbose Quarter
lake env leanchecker --verbose SwitchBound
lake env leanchecker --verbose WalkBound
lake env leanchecker --verbose AllMinima
lake env lean GraphChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import AllMinima
#print axioms DiscreteTheory.Motion.criterion
#print axioms DiscreteTheory.Motion.minimum
#print axioms DiscreteTheory.Motion.minimizers
#print axioms DiscreteTheory.Motion.quarter_switch
#print axioms DiscreteTheory.Motion.lower
#print axioms DiscreteTheory.Motion.classification
#print axioms DiscreteTheory.Motion.exact_test
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['DiscreteTheory.Motion.criterion', 'DiscreteTheory.Motion.minimum', 'DiscreteTheory.Motion.minimizers', 'DiscreteTheory.Motion.quarter_switch', 'DiscreteTheory.Motion.lower', 'DiscreteTheory.Motion.classification', 'DiscreteTheory.Motion.exact_test']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 4
test "$(grep -ic "error:" <<<"$error")" = 4
grep -Fq -- 't ≤ (moved π).card' <<<"$error"
grep -Fq -- 't + 1 ≤ (moved π).card' <<<"$error"
grep -Fq -- '∃ a, f = onBlock' <<<"$error"
grep -Fq -- 'f = onBlock (spanAt A u) 0' <<<"$error"
grep -Fq -- '4 * (moved π).card' <<<"$error"
grep -Fq -- '3 * (moved σ).card' <<<"$error"
grep -Fq -- 'Fintype.card ↥(spanAt A u) = t' <<<"$error"
grep -Fq -- 'Fintype.card ↥(spanAt A u) = t + 1' <<<"$error"
printf "%s\n" "Four negative type checks passed."

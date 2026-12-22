#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Arity
lake env leanchecker --verbose Switch
lake env leanchecker --verbose CosetMotion
lake env leanchecker --verbose LocalLinear
lake env leanchecker --verbose BlockSizes
lake env leanchecker --verbose Interpolate
lake env leanchecker --verbose Directions
lake env leanchecker --verbose Arity
lake env lean ArityChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Arity
#print axioms DiscreteTheory.Motion.linear_on_pairs
#print axioms DiscreteTheory.Motion.independent_test
#print axioms DiscreteTheory.Motion.cutoff
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['DiscreteTheory.Motion.linear_on_pairs', 'DiscreteTheory.Motion.independent_test', 'DiscreteTheory.Motion.cutoff']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- 'linear_on_pairs two A nz f good pointed x y' <<<"$error"
grep -Fq -- 'L z = DiscreteTheory.Motion.flip u f z' <<<"$error"
grep -Fq -- '2 < Fintype.card ↥(spanAt A u)' <<<"$error"
grep -Fq -- '2 ≤ Fintype.card ↥(spanAt A u)' <<<"$error"
grep -Fq -- '2 * Fintype.card ↥(spanAt A u) < Fintype.card G' <<<"$error"
grep -Fq -- '2 * Fintype.card ↥(spanAt A u) ≤ Fintype.card G' <<<"$error"
printf "%s\n" "Three negative type checks passed."

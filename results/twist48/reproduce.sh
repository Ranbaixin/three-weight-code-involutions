#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build TwistSolution
lake env leanchecker --verbose CodeSpec
lake env leanchecker --verbose Moments
lake env leanchecker --verbose Involutions
lake env leanchecker --verbose Solution
lake env leanchecker --verbose Reduction
lake env leanchecker --verbose Quadratic
lake env leanchecker --verbose Fixed
lake env leanchecker --verbose ExcludeEight
lake env leanchecker --verbose Correlation
lake env leanchecker --verbose ExcludeTwo
lake env leanchecker --verbose Witness
lake env leanchecker --verbose Cycles
lake env leanchecker --verbose Maximum
lake env leanchecker --verbose Projective
lake env leanchecker --verbose Unrestricted
lake env leanchecker --verbose Radical
lake env leanchecker --verbose Layers
lake env leanchecker --verbose NormalForm
lake env leanchecker --verbose Certificate
lake env leanchecker --verbose RankRoute
lake env leanchecker --verbose RankTwo
lake env leanchecker --verbose PlaneBound
lake env leanchecker --verbose FrequencyCut
lake env leanchecker --verbose Cubic64
lake env leanchecker --verbose Slices
lake env leanchecker --verbose SliceFourier
lake env leanchecker --verbose DirectionCount
lake env leanchecker --verbose DirectionSplit
lake env leanchecker --verbose SlicePeriods
lake env leanchecker --verbose SliceShape
lake env leanchecker --verbose SliceCore
lake env leanchecker --verbose SliceLocal
lake env leanchecker --verbose SliceEnergy
lake env leanchecker --verbose SliceBig
lake env leanchecker --verbose SliceRank
lake env leanchecker --verbose CubeParity
lake env leanchecker --verbose TwistBias
lake env leanchecker --verbose TwistTriple
lake env leanchecker --verbose TwistPlane
lake env leanchecker --verbose TwistSlices
lake env leanchecker --verbose TwistFrame
lake env leanchecker --verbose TwistSolution
lake env lean TwistChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import TwistSolution
#print axioms SliceStatement.Unrestricted.Twist.six_split
#print axioms SliceStatement.Unrestricted.Twist.profiles_at
#print axioms SliceStatement.Unrestricted.Twist.triples
#print axioms SliceStatement.Unrestricted.Twist.bias
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['SliceStatement.Unrestricted.Twist.six_split', 'SliceStatement.Unrestricted.Twist.profiles_at', 'SliceStatement.Unrestricted.Twist.triples', 'SliceStatement.Unrestricted.Twist.bias']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: application type mismatch" <<<"$error")" = 1
test "$(grep -ic "error:" <<<"$error")" = 1
grep -Fq -- -182 <<<"$error"
grep -Fq -- -184 <<<"$error"
printf "%s\n" "One negative type check passed."

#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Distance42
lake env leanchecker --verbose FlatMoments
lake env leanchecker --verbose FlatOrth
lake env leanchecker --verbose PointSets
lake env leanchecker --verbose PointBound
lake env leanchecker --verbose FlatGap
lake env leanchecker --verbose PlaneDefs
lake env leanchecker --verbose PlaneReduction
lake env leanchecker --verbose PlaneSeven
lake env leanchecker --verbose PlaneSharp
lake env leanchecker --verbose PlaneSpectrum
lake env leanchecker --verbose AutoSupport
lake env leanchecker --verbose Sharp42
lake env leanchecker --verbose HighSupport
lake env leanchecker --verbose FourBound
lake env leanchecker --verbose FourSharp
lake env leanchecker --verbose SixSharp
lake env leanchecker --verbose Delta42
lake env leanchecker --verbose Polar42
lake env leanchecker --verbose QuadraticSmall
lake env leanchecker --verbose Distance42
lake env lean DistanceChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Distance42
#print axioms FlatGap.high_weight_four
#print axioms FlatGap.four_attained
#print axioms FlatGap.four_attained_six
#print axioms FlatGap.rigidity
#print axioms FlatGap.distance_spectrum
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FlatGap.high_weight_four', 'FlatGap.four_attained', 'FlatGap.four_attained_six', 'FlatGap.rigidity', 'FlatGap.distance_spectrum']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 5
test "$(grep -ic "error:" <<<"$error")" = 5
grep -Fq -- FlatGap.high_weight_four <<<"$error"
grep -Fq -- FlatGap.four_attained <<<"$error"
grep -Fq -- FlatGap.four_attained_six <<<"$error"
grep -Fq -- FlatGap.rigidity <<<"$error"
grep -Fq -- FlatGap.distance_spectrum <<<"$error"
printf "%s\n" "Five negative type checks passed."

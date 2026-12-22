#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build LineSharp
lake env leanchecker --verbose CodeSpec
lake env leanchecker --verbose Moments
lake env leanchecker --verbose Energy
lake env leanchecker --verbose Cut
lake env leanchecker --verbose Derivative
lake env leanchecker --verbose Tile
lake env leanchecker --verbose CompareSlices
lake env leanchecker --verbose SmallDirection
lake env leanchecker --verbose Exclude
lake env leanchecker --verbose Four
lake env leanchecker --verbose Extremal
lake env leanchecker --verbose Plane
lake env leanchecker --verbose Spectrum
lake env leanchecker --verbose PairObstruction
lake env leanchecker --verbose CubicSpectrum
lake env leanchecker --verbose HyperCorrelation
lake env leanchecker --verbose Split28
lake env leanchecker --verbose Slices28
lake env leanchecker --verbose Cover28
lake env leanchecker --verbose Hyperplane28
lake env leanchecker --verbose Sharp43
lake env leanchecker --verbose LineProjection
lake env leanchecker --verbose LineSharp
lake env lean LineChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import LineSharp
#print axioms noProjective43
#print axioms lineMaximum
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['noProjective43', 'lineMaximum']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- 'noProjective43 C dim' <<<"$error"
grep -Fq -- '↥C = 6' <<<"$error"
grep -Fq -- '↥C = 7' <<<"$error"
grep -Fq -- '    3' <<<"$error"
grep -Fq -- '    4' <<<"$error"
grep -Fq -- '    5' <<<"$error"
printf "%s\n" "Three negative type checks passed."

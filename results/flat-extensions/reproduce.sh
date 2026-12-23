#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build PlaneSpectrum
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
lake env lean ExtensionChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import PlaneSpectrum
#print axioms FlatPlane.gap
#print axioms FlatPlane.both
#print axioms FlatGap.doubles
#print axioms FlatGap.fano
#print axioms FlatGap.all_matched
#print axioms FlatPlane.spectrum
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FlatPlane.gap', 'FlatPlane.both', 'FlatGap.doubles', 'FlatGap.fano', 'FlatGap.all_matched', 'FlatPlane.spectrum']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 6
test "$(grep -ic "error:" <<<"$error")" = 6
grep -Fq -- FlatPlane.gap <<<"$error"
grep -Fq -- FlatPlane.both <<<"$error"
grep -Fq -- FlatGap.doubles <<<"$error"
grep -Fq -- FlatGap.fano <<<"$error"
grep -Fq -- FlatGap.all_matched <<<"$error"
grep -Fq -- FlatPlane.spectrum <<<"$error"
printf "%s\n" "Six negative type checks passed."

#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build HeavySpectrum
lake env leanchecker --verbose FlatMoments
lake env leanchecker --verbose HighSupport
lake env leanchecker --verbose FourBound
lake env leanchecker --verbose FourSharp
lake env leanchecker --verbose SixSharp
lake env leanchecker --verbose Dimension42
lake env leanchecker --verbose HeavyLower
lake env leanchecker --verbose HeavyUpper
lake env leanchecker --verbose Heavy35
lake env leanchecker --verbose HeavyWitness
lake env leanchecker --verbose HeavySpectrum
lake env lean HeavyChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import HeavySpectrum
#print axioms HeavySpectrum.spectrum
#print axioms HeavySpectrum.projected
#print axioms HeavySpectrum.unique
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['HeavySpectrum.spectrum', 'HeavySpectrum.projected', 'HeavySpectrum.unique']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- HeavySpectrum.spectrum <<<"$error"
grep -Fq -- HeavySpectrum.projected <<<"$error"
grep -Fq -- HeavySpectrum.unique <<<"$error"
printf "%s\n" "Three negative type checks passed."

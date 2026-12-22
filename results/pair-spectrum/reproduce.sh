#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build ExactRange
lake env leanchecker --verbose CodeSpec
lake env leanchecker --verbose Moments
lake env leanchecker --verbose Universal
lake env leanchecker --verbose PairFamily
lake env leanchecker --verbose Rank
lake env leanchecker --verbose SharpBound
lake env leanchecker --verbose Parameter
lake env leanchecker --verbose Bilinear
lake env leanchecker --verbose Restrict
lake env leanchecker --verbose Family
lake env leanchecker --verbose FirstRank
lake env leanchecker --verbose ExactRange
lake env lean FamilyChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import ExactRange
#print axioms ThreeWeight.General.Pairs.maximum
#print axioms ThreeWeight.General.Pairs.spectrum
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.General.Pairs.maximum', 'ThreeWeight.General.Pairs.spectrum']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 4
test "$(grep -ic "error:" <<<"$error")" = 4
grep -Fq -- 'maximum u t n hu ht hn' <<<"$error"
grep -Fq -- '(3 * u + 1)' <<<"$error"
grep -Fq -- '2 * u < k ∧ k ≤ 3 * u' <<<"$error"
grep -Fq -- '2 * u ≤ k ∧ k ≤ 3 * u' <<<"$error"
grep -Fq -- 'distinct C ∧ allThree t n C' <<<"$error"
grep -Fq -- 'distinct C) ↔' <<<"$error"
grep -Fq -- 'n = t * (t + 1)' <<<"$error"
grep -Fq -- 'n = t * (t - 1)' <<<"$error"
printf "%s\n" "Four negative type checks passed."

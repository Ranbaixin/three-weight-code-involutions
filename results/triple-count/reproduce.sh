#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build TranslateSolution
lake env leanchecker --verbose CodeSpec
lake env leanchecker --verbose Moments
lake env leanchecker --verbose Energy
lake env leanchecker --verbose Triples
lake env leanchecker --verbose Distinct
lake env leanchecker --verbose TranslateSolution
lake env lean TranslateChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import TranslateSolution
#print axioms Triple48.totals
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Triple48.totals']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then
  echo 'Invalid variant accepted' >&2
  exit 1
fi
grep -qi 'type mismatch' <<<"$error"

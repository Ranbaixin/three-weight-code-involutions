#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build CentralSolution
lake env leanchecker --verbose CodeSpec
lake env leanchecker --verbose Moments
lake env leanchecker --verbose Universal
lake env leanchecker --verbose Cubic
lake env leanchecker --verbose Vacuity
lake env leanchecker --verbose CentralSolution
lake env lean CentralChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import CentralSolution
#print axioms ThreeWeight.General.dimension_obstruction
#print axioms ThreeWeight.General.cubic_divisibility
#print axioms ThreeWeight.General.length32
#print axioms ThreeWeight.General.length40
#print axioms ThreeWeight.General.length96
#print axioms ThreeWeight.General.ruledOut
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.General.dimension_obstruction', 'ThreeWeight.General.cubic_divisibility', 'ThreeWeight.General.length32', 'ThreeWeight.General.length40', 'ThreeWeight.General.length96', 'ThreeWeight.General.ruledOut']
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

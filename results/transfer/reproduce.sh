#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build ComplementSolution
lake env leanchecker --verbose ComplementSolution
lake env lean ComplementChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import ComplementSolution
#print axioms AdjoinOnes.dimension_iff
#print axioms AdjoinOnes.maximum_transfer
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['AdjoinOnes.dimension_iff', 'AdjoinOnes.maximum_transfer']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

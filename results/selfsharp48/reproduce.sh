#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build SharpSolution
lake env leanchecker --verbose SharpSolution
lake env lean SharpChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import SharpSolution
#print axioms ThreeWeight.maximum_self_complementary_arbitrary
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.maximum_self_complementary_arbitrary']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

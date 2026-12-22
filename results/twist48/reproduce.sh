#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build TwistSolution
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

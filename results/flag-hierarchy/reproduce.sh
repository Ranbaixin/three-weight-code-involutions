#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution
for m in CodeSpec Moments Energy Flat FrameExample FlagBase FlagCap FlagChain FlagFacts FlagMass Solution; do lake env leanchecker --verbose "$m"; done
lake env lean Challenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms Flag48.two_flags
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Flag48.two_flags']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS
bad=$(mktemp)
trap 'rm -f "$bad"' EXIT
if lake env lean --stdin < negative.in >"$bad" 2>&1; then exit 1; fi
grep -F '≤ 6' "$bad"
grep -F '≤ 7' "$bad"

#!/usr/bin/env bash
# No network submission. Run lake exe cache get first on a fresh clone.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lake build Projective SelfComplementary
mkdir -p .lake
work=$(mktemp -d "$PWD/.lake/replay.XXXXXXXX")
trap 'rm -f -- "$work"/{kernel.log,audit.txt,search.json,independent.txt,check}; rmdir "$work"' EXIT

# Check every local module used by the sharp theorems.
lake env bash -euo pipefail -c '
  work=$1
  modules=(CodeSpec Moments Involutions Solution Reduction Quadratic Fixed ExcludeEight
           Correlation ExcludeTwo Witness Cycles Maximum Projective AdjoinOnes SelfComplementary)
  leanchecker --verbose "${modules[@]}" > "$work/kernel.log" 2>&1 || {
    cat "$work/kernel.log"
    exit 1
  }
  for module in "${modules[@]}"; do
    grep -Fx "replaying $module" "$work/kernel.log"
  done
  lean --stdin <<LEAN | tee "$work/audit.txt"
import Projective
import SelfComplementary
#print axioms ThreeWeight.self_complementary_maximum_nine
#print axioms ThreeWeight.maximum_including_zero_columns
#print axioms ThreeWeight.maximum_dimension_eight
#print axioms ThreeWeight.projective_maximum_dimension_eight
#print axioms ThreeWeight.three_cycles_excluded
#print axioms ThreeWeight.dimension_at_most_eight
#print axioms ThreeWeight.Example8.example_exists
LEAN
' bash "$work" &
proof=$!
(
  python3 -B check_example.py
  python3 -B compare.py
  python3 -B search.py > "$work/search.json"
  cmp results.json "$work/search.json"
  "${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror check.cpp -o "$work/check"
  "$work/check" | tee "$work/independent.txt"
) &
search=$!

status=0
wait "$proof" || status=$?
wait "$search" || status=$?
if (( status )); then exit "$status"; fi

for name in self_complementary_maximum_nine maximum_including_zero_columns maximum_dimension_eight projective_maximum_dimension_eight three_cycles_excluded \
            dimension_at_most_eight Example8.example_exists; do
  grep -Fqx "'ThreeWeight.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit.txt"
done

python3 - "$work" <<'PY'
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])
data = json.loads((root / "search.json").read_text())
lines = (root / "independent.txt").read_text().splitlines()
if len(lines) != 2:
    raise SystemExit("incomplete independent report")
for line, (branch, fields) in zip(lines, (
    ("fixed_one", ("representatives", "candidates", "survivors")),
    ("fixed_three", ("multisets", "pairs", "survivors")),
)):
    name, *items = line.split()
    got = dict(item.split("=") for item in items)
    if (name != branch or data[branch]["survivors"] != 0
            or any(int(got[key]) != data[branch][key] for key in fields)):
        raise SystemExit("independent counts disagree: " + line)
if lines[0].split()[1] != "basis_forms=152415":
    raise SystemExit("unexpected coverage of the four-axis search")
print("All maximum theorems replayed. Both independent searches passed.")
PY

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
mkdir -p .lake
work=$(mktemp -d "$PWD/.lake/unrestricted.XXXXXXXX")
trap 'rm -f -- "$work"/{kernel.log,audit.txt,check.lean,spectra,direct,inverse,mass,passed,report}; rmdir "$work"' EXIT

proof() {
  lake build Certificate
  local modules=(CodeSpec Moments Involutions Solution Reduction Quadratic Fixed ExcludeEight
                 Correlation ExcludeTwo Witness Cycles Maximum Projective Unrestricted Radical Layers NormalForm Certificate)
  lake env leanchecker --verbose "${modules[@]}" > "$work/kernel.log" 2>&1 || {
    cat "$work/kernel.log"
    return 1
  }
  for m in "${modules[@]}"; do grep -Fx "replaying $m" "$work/kernel.log"; done
  local decls=(exists_iff maximum_iff Lift.spectrum_eq Spectrum.plus_count quadratic_square
               Spectrum.rank_filter Spectrum.small_radical_codimension
               inversion Lift.row Lift.paired Lift.layer_mod Lift.sizes model_transform obstruction
               affine_transform Spectrum.normalize model_no_units model_axis model_planes balanced
               finite_iff_model exclusion_of_checks maximum_of_checks three_weight_maximum_of_checks)
  {
    echo 'import Certificate'
    for t in "${decls[@]}"; do echo "#print axioms ThreeWeight.Unrestricted.$t"; done
  } > "$work/check.lean"
  lake env lean --stdin < "$work/check.lean" | tee "$work/audit.txt"
  for t in "${decls[@]}"; do
    grep -Fqx "'ThreeWeight.Unrestricted.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/audit.txt"
  done
}
finite() {
  for name in spectra direct inverse mass; do
    "${CXX:-g++}" -std=c++20 -O3 -Wall -Wextra -Werror "unrestricted/$name.cpp" -o "$work/$name"
  done
  python3 -B unrestricted/catalogue.py > "$work/passed" 2> "$work/report"
  cat "$work/passed" >> "$work/report"
  "$work/spectra" < "$work/passed" >> "$work/report"
  python3 -B unrestricted/mass.py "$work/mass" "$work/report" >> "$work/report"
  "$work/direct" >> "$work/report"
  "$work/inverse" >> "$work/report"
  cat "$work/report"
  diff -u unrestricted/expected.txt "$work/report"
}
case "${1:-all}" in
  --finite) finite ;;
  --lean) proof ;;
  all)
    proof &
    lean_pid=$!
    finite &
    check_pid=$!
    result=0
    wait "$lean_pid" || result=$?
    wait "$check_pid" || result=$?
    exit "$result" ;;
  *) echo 'Use --finite, --lean or no argument' >&2; exit 2 ;;
esac

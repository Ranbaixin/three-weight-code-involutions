#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build ShortSolution
lake env leanchecker --verbose CodeSpec
lake env leanchecker --verbose Moments
lake env leanchecker --verbose Universal
lake env leanchecker --verbose Cubic
lake env leanchecker --verbose PairRigidity
lake env leanchecker --verbose Sharp32
lake env leanchecker --verbose Distribution32
lake env leanchecker --verbose Complement32Defs
lake env leanchecker --verbose Complement32Basic
lake env leanchecker --verbose Complement32Graph
lake env leanchecker --verbose Complement32Count
lake env leanchecker --verbose Complement32
lake env leanchecker --verbose Equiv32
lake env leanchecker --verbose Sep32Defs
lake env leanchecker --verbose Sep32Coset
lake env leanchecker --verbose Sep32Rotation
lake env leanchecker --verbose Sep32Normalize
lake env leanchecker --verbose Sep32
lake env leanchecker --verbose Orbit32Defs
lake env leanchecker --verbose Orbit32Span
lake env leanchecker --verbose Orbit32Weight
lake env leanchecker --verbose Orbit32Parent3
lake env leanchecker --verbose Orbit32Parent5
lake env leanchecker --verbose Orbit32Reduction
lake env leanchecker --verbose Orbit32Moves
lake env leanchecker --verbose Orbit32Action3
lake env leanchecker --verbose Orbit32Action5
lake env leanchecker --verbose Orbit32
lake env leanchecker --verbose Proj32Defs
lake env leanchecker --verbose Proj32Fourier
lake env leanchecker --verbose Proj32Spectrum
lake env leanchecker --verbose Proj32
lake env leanchecker --verbose Clique32Defs
lake env leanchecker --verbose Clique32Rows
lake env leanchecker --verbose Clique32
lake env leanchecker --verbose Anchor32
lake env leanchecker --verbose Split32
lake env leanchecker --verbose Frame32
lake env leanchecker --verbose Grid32
lake env leanchecker --verbose Inject32
lake env leanchecker --verbose Reframe32
lake env leanchecker --verbose Tail32
lake env leanchecker --verbose Masks32
lake env leanchecker --verbose Sort32
lake env leanchecker --verbose Reduce32
lake env leanchecker --verbose Fit32
lake env leanchecker --verbose Cells32
lake env leanchecker --verbose Four32
lake env leanchecker --verbose Residue19Moment
lake env leanchecker --verbose Puncture32Residual
lake env leanchecker --verbose Puncture32Parity
lake env leanchecker --verbose Puncture32
lake env leanchecker --verbose ClassSize32
lake env leanchecker --verbose ParentBound32
lake env leanchecker --verbose Example19
lake env leanchecker --verbose Short13
lake env leanchecker --verbose Shorten19
lake env leanchecker --verbose Short19Elementary
lake env leanchecker --verbose All32
lake env leanchecker --verbose Aut32Graph
lake env leanchecker --verbose Aut32Invariant
lake env leanchecker --verbose Aut32Table3
lake env leanchecker --verbose Aut32Table5
lake env leanchecker --verbose Aut32Moves
lake env leanchecker --verbose Aut32Group
lake env leanchecker --verbose Aut32GroupCommon
lake env leanchecker --verbose Aut32Transfer
lake env leanchecker --verbose Aut32Mass
lake env leanchecker --verbose Complete32
lake env leanchecker --verbose Puncture17Cut
lake env leanchecker --verbose Puncture17Moment
lake env leanchecker --verbose Puncture17
lake env leanchecker --verbose Pack31
lake env leanchecker --verbose Reset31
lake env leanchecker --verbose Coset31
lake env leanchecker --verbose Words31
lake env leanchecker --verbose Lift31
lake env leanchecker --verbose Lift4
lake env leanchecker --verbose Heavy31Core
lake env leanchecker --verbose Heavy31
lake env leanchecker --verbose Cubic31
lake env leanchecker --verbose Force31
lake env leanchecker --verbose Pad31Basic
lake env leanchecker --verbose Pad31Equiv
lake env leanchecker --verbose Pad31
lake env leanchecker --verbose Distance31
lake env leanchecker --verbose Pad31Orders
lake env leanchecker --verbose Pad31Cycle
lake env leanchecker --verbose Pad31Isomorphism
lake env leanchecker --verbose Radius31
lake env leanchecker --verbose OrderMass
lake env leanchecker --verbose Orderings31
lake env leanchecker --verbose CyclicCount
lake env leanchecker --verbose Structure31
lake env leanchecker --verbose DualMacWilliams
lake env leanchecker --verbose DualProfiles
lake env leanchecker --verbose DualDistance
lake env leanchecker --verbose DualIncidence
lake env leanchecker --verbose DualDesign
lake env leanchecker --verbose DualRadius
lake env leanchecker --verbose ShortSolution
lake env lean ShortChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import ShortSolution
#print axioms ThreeWeight.General.Base31.forced
#print axioms ThreeWeight.General.Distance31.optimal
#print axioms ThreeWeight.General.Distance31.profile
#print axioms ThreeWeight.General.Distance31.parent_iff
#print axioms ThreeWeight.General.Distance31.unique_extension
#print axioms ThreeWeight.General.Distance31.labelled_bijection
#print axioms ThreeWeight.General.Distance31.symmetry
#print axioms ThreeWeight.General.Distance31.cyclic_classes
#print axioms ThreeWeight.General.Distance31.labelled_per_class
#print axioms ThreeWeight.General.Distance31.labelled_count
#print axioms ThreeWeight.General.CyclicMass.per_class
#print axioms ThreeWeight.General.CyclicMass.all_cyclic
#print axioms ThreeWeight.General.Distance31.radius
#print axioms ThreeWeight.General.Distance31.deepest_iff
#print axioms ThreeWeight.General.Distance31.outer_distances
#print axioms ThreeWeight.General.Distance31.farthest_count
#print axioms ThreeWeight.General.BinaryDual.macWilliams
#print axioms ThreeWeight.General.BinaryDual.spectrum31
#print axioms ThreeWeight.General.BinaryDual.spectrum32
#print axioms ThreeWeight.General.BinaryDual.dual31
#print axioms ThreeWeight.General.BinaryDual.dual32
#print axioms ThreeWeight.General.BinaryDual.design31
#print axioms ThreeWeight.General.BinaryDual.design32
#print axioms ThreeWeight.General.BinaryDual.hamming
#print axioms ThreeWeight.General.BinaryDual.packing31
#print axioms ThreeWeight.General.BinaryDual.packing32
#print axioms ThreeWeight.General.BinaryDual.radius31
#print axioms ThreeWeight.General.BinaryDual.radius32
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.General.Base31.forced', 'ThreeWeight.General.Distance31.optimal', 'ThreeWeight.General.Distance31.profile', 'ThreeWeight.General.Distance31.parent_iff', 'ThreeWeight.General.Distance31.unique_extension', 'ThreeWeight.General.Distance31.labelled_bijection', 'ThreeWeight.General.Distance31.symmetry', 'ThreeWeight.General.Distance31.cyclic_classes', 'ThreeWeight.General.Distance31.labelled_per_class', 'ThreeWeight.General.Distance31.labelled_count', 'ThreeWeight.General.CyclicMass.per_class', 'ThreeWeight.General.CyclicMass.all_cyclic', 'ThreeWeight.General.Distance31.radius', 'ThreeWeight.General.Distance31.deepest_iff', 'ThreeWeight.General.Distance31.outer_distances', 'ThreeWeight.General.Distance31.farthest_count', 'ThreeWeight.General.BinaryDual.macWilliams', 'ThreeWeight.General.BinaryDual.spectrum31', 'ThreeWeight.General.BinaryDual.spectrum32', 'ThreeWeight.General.BinaryDual.dual31', 'ThreeWeight.General.BinaryDual.dual32', 'ThreeWeight.General.BinaryDual.design31', 'ThreeWeight.General.BinaryDual.design32', 'ThreeWeight.General.BinaryDual.hamming', 'ThreeWeight.General.BinaryDual.packing31', 'ThreeWeight.General.BinaryDual.packing32', 'ThreeWeight.General.BinaryDual.radius31', 'ThreeWeight.General.BinaryDual.radius32']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 20
test "$(grep -ic "error:" <<<"$error")" = 20
grep -Fq -- '= 20' <<<"$error"
grep -Fq -- '= 22' <<<"$error"
grep -Fq -- '≤ 10' <<<"$error"
grep -Fq -- '≤ 9' <<<"$error"
grep -Fq -- '= 310' <<<"$error"
grep -Fq -- '= 309' <<<"$error"
grep -Fq -- '= 11' <<<"$error"
grep -Fq -- '= 12' <<<"$error"
grep -Fq -- '= 155' <<<"$error"
grep -Fq -- '= 5' <<<"$error"
grep -Fq -- '* 155' <<<"$error"
grep -Fq -- '* 156' <<<"$error"
grep -Fq -- '= 6' <<<"$error"
grep -Fq -- '= 5' <<<"$error"
grep -Fq -- '≤ 11' <<<"$error"
grep -Fq -- '≤ 10' <<<"$error"
grep -Fq -- 'anti y ∈ C' <<<"$error"
grep -Fq -- 'y ∈ C' <<<"$error"
grep -Fq -- '= 186' <<<"$error"
grep -Fq -- '= 155' <<<"$error"
grep -Fq -- '= 1024' <<<"$error"
grep -Fq -- '= 1023' <<<"$error"
grep -Fq -- '5 = 186' <<<"$error"
grep -Fq -- '5 = 187' <<<"$error"
grep -Fq -- '= 4' <<<"$error"
grep -Fq -- '= 3' <<<"$error"
grep -Fq -- '≤ 3' <<<"$error"
grep -Fq -- '≤ 2' <<<"$error"
grep -Fq -- '2 * Nat.factorial 31' <<<"$error"
grep -Fq -- '1 * Nat.factorial 31' <<<"$error"
grep -Fq -- '= 12' <<<"$error"
grep -Fq -- '= 15' <<<"$error"
grep -Fq -- '= 992' <<<"$error"
grep -Fq -- '= 993' <<<"$error"
grep -Fq -- '= 4' <<<"$error"
grep -Fq -- '= 5' <<<"$error"
grep -Fq -- '≤ 4' <<<"$error"
grep -Fq -- '≤ 3' <<<"$error"
grep -Fq -- '= 40' <<<"$error"
grep -Fq -- '= 39' <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('= 20', '= 22'), ('≤ 10', '≤ 9'), ('= 310', '= 309'), ('= 11', '= 12'), ('= 155', '= 5'), ('* 155', '* 156'), ('= 6', '= 5'), ('≤ 11', '≤ 10'), ('anti y ∈ C', 'y ∈ C'), ('= 186', '= 155'), ('= 1024', '= 1023'), ('5 = 186', '5 = 187'), ('= 4', '= 3'), ('≤ 3', '≤ 2'), ('2 * Nat.factorial 31', '1 * Nat.factorial 31'), ('= 12', '= 15'), ('= 992', '= 993'), ('= 4', '= 5'), ('≤ 4', '≤ 3'), ('= 40', '= 39')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Twenty negative type checks passed."

#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Complete32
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
lake env lean AllChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Complete32
#print axioms ThreeWeight.General.square_bound
#print axioms ThreeWeight.General.length32_pair_criterion
#print axioms ThreeWeight.General.Sharp32.optimal
#print axioms ThreeWeight.General.Sharp32.spectrum
#print axioms ThreeWeight.General.Sharp32.extension_spec
#print axioms ThreeWeight.General.Sharp32.selfComplementary
#print axioms ThreeWeight.General.Sharp32.extended_spectrum
#print axioms ThreeWeight.General.Sharp32.complement_iff
#print axioms ThreeWeight.General.Sharp32.two_parents
#print axioms ThreeWeight.General.Sharp32.equivalence_criterion
#print axioms ThreeWeight.General.Sharp32.four_classes
#print axioms ThreeWeight.General.Sharp32.class_size
#print axioms ThreeWeight.General.Parent32.short_optimal
#print axioms ThreeWeight.General.Parent32.forced
#print axioms ThreeWeight.General.Parent32.optimal_parents
#print axioms ThreeWeight.General.Group32.parent_automorphisms
#print axioms ThreeWeight.General.Group32.complement_automorphisms
#print axioms ThreeWeight.General.Group32.parent_count
#print axioms ThreeWeight.General.Group32.complement_count
#print axioms ThreeWeight.General.Group32.same_group
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.General.square_bound', 'ThreeWeight.General.length32_pair_criterion', 'ThreeWeight.General.Sharp32.optimal', 'ThreeWeight.General.Sharp32.spectrum', 'ThreeWeight.General.Sharp32.extension_spec', 'ThreeWeight.General.Sharp32.selfComplementary', 'ThreeWeight.General.Sharp32.extended_spectrum', 'ThreeWeight.General.Sharp32.complement_iff', 'ThreeWeight.General.Sharp32.two_parents', 'ThreeWeight.General.Sharp32.equivalence_criterion', 'ThreeWeight.General.Sharp32.four_classes', 'ThreeWeight.General.Sharp32.class_size', 'ThreeWeight.General.Parent32.short_optimal', 'ThreeWeight.General.Parent32.forced', 'ThreeWeight.General.Parent32.optimal_parents', 'ThreeWeight.General.Group32.parent_automorphisms', 'ThreeWeight.General.Group32.complement_automorphisms', 'ThreeWeight.General.Group32.parent_count', 'ThreeWeight.General.Group32.complement_count', 'ThreeWeight.General.Group32.same_group']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 14
test "$(grep -ic "error:" <<<"$error")" = 14
grep -Fq -- '= 1024' <<<"$error"
grep -Fq -- '= 1023' <<<"$error"
grep -Fq -- '= 992' <<<"$error"
grep -Fq -- '= 32' <<<"$error"
grep -Fq -- '∧ zeros C = zeros E' <<<"$error"
grep -Fq -- 'Equivalent C E ↔ Equivalent (extension C) (extension E)' <<<"$error"
grep -Fq -- 'Fin 4' <<<"$error"
grep -Fq -- 'Fin 3' <<<"$error"
grep -Fq -- '310 527 186' <<<"$error"
grep -Fq -- '309 527 187' <<<"$error"
grep -Fq -- 'then 992 else 32' <<<"$error"
grep -Fq -- 'then 32 else 992' <<<"$error"
grep -Fq -- '≤ 9' <<<"$error"
grep -Fq -- '≤ 8' <<<"$error"
grep -Fq -- '12 ≤ wt' <<<"$error"
grep -Fq -- '11 ≤ wt' <<<"$error"
grep -Fq -- '≤ 11' <<<"$error"
grep -Fq -- '≤ 10' <<<"$error"
grep -Fq -- 'order D = 4960' <<<"$error"
grep -Fq -- 'order D = 155' <<<"$error"
grep -Fq -- 'then 5 else 155' <<<"$error"
grep -Fq -- 'then 155 else 5' <<<"$error"
grep -Fq -- '2 * Nat.factorial 32' <<<"$error"
grep -Fq -- '1 * Nat.factorial 32' <<<"$error"
grep -Fq -- '2 * Nat.factorial 32' <<<"$error"
grep -Fq -- '4 * Nat.factorial 32' <<<"$error"
grep -Fq -- 'w ∈ E ↔' <<<"$error"
grep -Fq -- '∃ w ∈ E,' <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('= 1024', '= 1023'), ('= 992', '= 32'), ('∧ zeros C = zeros E', 'Equivalent C E ↔ Equivalent (extension C) (extension E)'), ('Fin 4', 'Fin 3'), ('310 527 186', '309 527 187'), ('then 992 else 32', 'then 32 else 992'), ('≤ 9', '≤ 8'), ('12 ≤ wt', '11 ≤ wt'), ('≤ 11', '≤ 10'), ('order D = 4960', 'order D = 155'), ('then 5 else 155', 'then 155 else 5'), ('2 * Nat.factorial 32', '1 * Nat.factorial 32'), ('2 * Nat.factorial 32', '4 * Nat.factorial 32'), ('w ∈ E ↔', '∃ w ∈ E,')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Fourteen negative type checks passed."

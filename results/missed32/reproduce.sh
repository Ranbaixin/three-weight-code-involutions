#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build MissedSolution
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
lake env leanchecker --verbose Radius31
lake env leanchecker --verbose Mass32Defs
lake env leanchecker --verbose Odd32Bits
lake env leanchecker --verbose Odd32Cover
lake env leanchecker --verbose Odd32Frame
lake env leanchecker --verbose Odd32Test
lake env leanchecker --verbose Odd32Check3
lake env leanchecker --verbose Odd32Check5
lake env leanchecker --verbose Odd32
lake env leanchecker --verbose Deep32Base
lake env leanchecker --verbose Pin32Base
lake env leanchecker --verbose Pin32Align
lake env leanchecker --verbose Pin32Force
lake env leanchecker --verbose Pin32
lake env leanchecker --verbose Mark32Bits
lake env leanchecker --verbose Mark32Lift
lake env leanchecker --verbose Mark32Normal
lake env leanchecker --verbose Mark32Stabilizers
lake env leanchecker --verbose Pin32LiftBase
lake env leanchecker --verbose Pin32LiftOrbit
lake env leanchecker --verbose Pin32LiftBits
lake env leanchecker --verbose Pin32LiftLinear
lake env leanchecker --verbose Pin32LiftAut
lake env leanchecker --verbose Pin32Lift
lake env leanchecker --verbose Mark32Orbit
lake env leanchecker --verbose Mark32Classes
lake env leanchecker --verbose Mark32Mass
lake env leanchecker --verbose Mark32Kinds
lake env leanchecker --verbose Mark32Character
lake env leanchecker --verbose Mark32Enumerator
lake env leanchecker --verbose Mark32Paired
lake env leanchecker --verbose Mark32Table
lake env leanchecker --verbose Mark32Triple
lake env leanchecker --verbose Mark32Incident
lake env leanchecker --verbose Mark32Radius
lake env leanchecker --verbose Tail32Spec
lake env leanchecker --verbose Sieve32Pack
lake env leanchecker --verbose Sieve32Visit
lake env leanchecker --verbose Sieve32Check3
lake env leanchecker --verbose Sieve32Weight
lake env leanchecker --verbose Sieve32Data3
lake env leanchecker --verbose Sieve32Check5
lake env leanchecker --verbose Sieve32Data5
lake env leanchecker --verbose Sieve32Probes
lake env leanchecker --verbose Sieve32Bound
lake env leanchecker --verbose Tail32Slice
lake env leanchecker --verbose Tail32Unit
lake env leanchecker --verbose Tail32Witness
lake env leanchecker --verbose Tail32Centers
lake env leanchecker --verbose Tail32Bijection
lake env leanchecker --verbose Tail32Count
lake env leanchecker --verbose Sieve32Outer
lake env leanchecker --verbose Sieve32Ten
lake env leanchecker --verbose Sieve32Penultimate
lake env leanchecker --verbose MissedSolution
lake env lean MissedChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import MissedSolution
#print axioms ThreeWeight.Missed.classification
#print axioms ThreeWeight.Missed.gap_iff
#print axioms ThreeWeight.Missed.positions
#print axioms ThreeWeight.Missed.triple_test
#print axioms ThreeWeight.Missed.mass
#print axioms ThreeWeight.Missed.mass_by_type
#print axioms ThreeWeight.Missed.mass_by_triple
#print axioms ThreeWeight.Missed.weights
#print axioms ThreeWeight.Missed.enumerator
#print axioms ThreeWeight.Missed.radius
#print axioms ThreeWeight.Missed.farthest
#print axioms ThreeWeight.Missed.farthest_count
#print axioms ThreeWeight.Missed.last_pair
#print axioms ThreeWeight.Missed.penultimate
#print axioms ThreeWeight.Missed.layer_count
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.Missed.classification', 'ThreeWeight.Missed.gap_iff', 'ThreeWeight.Missed.positions', 'ThreeWeight.Missed.triple_test', 'ThreeWeight.Missed.mass', 'ThreeWeight.Missed.mass_by_type', 'ThreeWeight.Missed.mass_by_triple', 'ThreeWeight.Missed.weights', 'ThreeWeight.Missed.enumerator', 'ThreeWeight.Missed.radius', 'ThreeWeight.Missed.farthest', 'ThreeWeight.Missed.farthest_count', 'ThreeWeight.Missed.last_pair', 'ThreeWeight.Missed.penultimate', 'ThreeWeight.Missed.layer_count']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 15
test "$(grep -ic "error:" <<<"$error")" = 15
grep -Fq -- '∃ r, Pattern r' <<<"$error"
grep -Fq -- '∀ (r : Index → Code 32), Pattern r' <<<"$error"
grep -Fq -- 'wt w % 2 = 0' <<<"$error"
grep -Fq -- 'wt w % 2 = 1' <<<"$error"
grep -Fq -- 'then 2' <<<"$error"
grep -Fq -- 'then 3' <<<"$error"
grep -Fq -- '  Triple C ↔' <<<"$error"
grep -Fq -- '¬Triple C ↔' <<<"$error"
grep -Fq -- 2017 <<<"$error"
grep -Fq -- 2018 <<<"$error"
grep -Fq -- 1984 <<<"$error"
grep -Fq -- 1983 <<<"$error"
grep -Fq -- 1054 <<<"$error"
grep -Fq -- 1055 <<<"$error"
grep -Fq -- 'wt w = 21' <<<"$error"
grep -Fq -- 'wt w = 22' <<<"$error"
grep -Fq -- '98 88' <<<"$error"
grep -Fq -- '97 89' <<<"$error"
grep -Fq -- 'Exact C one' <<<"$error"
grep -Fq -- 'Exact C 0' <<<"$error"
grep -Fq -- 'y + one ∈ C' <<<"$error"
grep -Fq -- 'y + one ∉ C' <<<"$error"
grep -Fq -- '= N C' <<<"$error"
grep -Fq -- '≠ N C' <<<"$error"
grep -Fq -- 'AtLeast D y 10' <<<"$error"
grep -Fq -- 'AtLeast D y 11' <<<"$error"
grep -Fq -- 'Exact D y 10' <<<"$error"
grep -Fq -- 'Exact D y 9' <<<"$error"
grep -Fq -- '31 * 1024' <<<"$error"
grep -Fq -- '32 * 1024' <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('∃ r, Pattern r', '∀ (r : Index → Code 32), Pattern r'), ('wt w % 2 = 0', 'wt w % 2 = 1'), ('then 2', 'then 3'), ('\n  Triple C ↔', '¬Triple C ↔'), ('2017', '2018'), ('1984', '1983'), ('1054', '1055'), ('wt w = 21', 'wt w = 22'), ('98 88', '97 89'), ('Exact C one', 'Exact C 0'), ('y + one ∈ C', 'y + one ∉ C'), ('= N C', '≠ N C'), ('AtLeast D y 10', 'AtLeast D y 11'), ('Exact D y 10', 'Exact D y 9'), ('31 * 1024', '32 * 1024')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Fifteen negative type checks passed."

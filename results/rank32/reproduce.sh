#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build RanksSolution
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
lake env leanchecker --verbose Mass32Defs
lake env leanchecker --verbose Odd32Bits
lake env leanchecker --verbose Odd32Cover
lake env leanchecker --verbose Odd32Frame
lake env leanchecker --verbose Odd32Test
lake env leanchecker --verbose Pin32Base
lake env leanchecker --verbose Pin32Align
lake env leanchecker --verbose Pin32Force
lake env leanchecker --verbose Pin32
lake env leanchecker --verbose Mark32Bits
lake env leanchecker --verbose Min31Witness
lake env leanchecker --verbose Min32RankTest
lake env leanchecker --verbose Min32RankRealize
lake env leanchecker --verbose Min32SetRestrict
lake env leanchecker --verbose Min32SetTest
lake env leanchecker --verbose Min32RankRows
lake env leanchecker --verbose Min31WitnessData
lake env leanchecker --verbose Min32SetRows
lake env leanchecker --verbose Min32SetRows0
lake env leanchecker --verbose Min32SetRows1
lake env leanchecker --verbose Min32SetRows2
lake env leanchecker --verbose Min32SetRows3
lake env leanchecker --verbose LowDualDefs
lake env leanchecker --verbose Min31ProjectDefs
lake env leanchecker --verbose LowDualWindow
lake env leanchecker --verbose LowDualMult
lake env leanchecker --verbose LowDualSpan
lake env leanchecker --verbose Min31Moments
lake env leanchecker --verbose Min31Counts
lake env leanchecker --verbose Min31Project
lake env leanchecker --verbose Min31Limit
lake env leanchecker --verbose Min31Collision
lake env leanchecker --verbose Min31Subgroup
lake env leanchecker --verbose Min31Quotient
lake env leanchecker --verbose Min31Exception
lake env leanchecker --verbose Pad31Basic
lake env leanchecker --verbose Min31ProjectPad
lake env leanchecker --verbose Min32RankBounds
lake env leanchecker --verbose Min32RankRows36
lake env leanchecker --verbose Min32RankRows37
lake env leanchecker --verbose Min32RankRows56
lake env leanchecker --verbose Min32RankRows57
lake env leanchecker --verbose Min31Example
lake env leanchecker --verbose Min32RankProfile
lake env leanchecker --verbose Min32RankAll
lake env leanchecker --verbose Min32SetCover
lake env leanchecker --verbose Min32SetMoment
lake env leanchecker --verbose Min32SetHole
lake env leanchecker --verbose Min32SetAll
lake env leanchecker --verbose Min31SetAll
lake env leanchecker --verbose Min31Defect
lake env leanchecker --verbose RanksSolution
lake env lean RanksChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import RanksSolution
#print axioms ThreeWeight.Ranks.projection
#print axioms ThreeWeight.Ranks.light_multiplicity
#print axioms ThreeWeight.Ranks.two_moments
#print axioms ThreeWeight.Ranks.quotient
#print axioms ThreeWeight.Ranks.generate
#print axioms ThreeWeight.Ranks.drop_two
#print axioms ThreeWeight.Ranks.interval31
#print axioms ThreeWeight.Ranks.gap_at_five
#print axioms ThreeWeight.Ranks.restrict_rank
#print axioms ThreeWeight.Ranks.spectrum32
#print axioms ThreeWeight.Ranks.threshold32
#print axioms ThreeWeight.Ranks.spectrum31
#print axioms ThreeWeight.Ranks.extremal31
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.Ranks.projection', 'ThreeWeight.Ranks.light_multiplicity', 'ThreeWeight.Ranks.two_moments', 'ThreeWeight.Ranks.quotient', 'ThreeWeight.Ranks.generate', 'ThreeWeight.Ranks.drop_two', 'ThreeWeight.Ranks.interval31', 'ThreeWeight.Ranks.gap_at_five', 'ThreeWeight.Ranks.restrict_rank', 'ThreeWeight.Ranks.spectrum32', 'ThreeWeight.Ranks.threshold32', 'ThreeWeight.Ranks.spectrum31', 'ThreeWeight.Ranks.extremal31']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 13
test "$(grep -ic "error:" <<<"$error")" = 13
grep -Fq -- 'j + 1' <<<"$error"
grep -Fq -- 'j - 1' <<<"$error"
grep -Fq -- '≤ 2 * (' <<<"$error"
grep -Fq -- '≤ 1 * (' <<<"$error"
grep -Fq -- '↑n ^ 2 - a' <<<"$error"
grep -Fq -- '↑n ^ 2 - 2 * a' <<<"$error"
grep -Fq -- 'j + 1' <<<"$error"
grep -Fq -- 'j - 1' <<<"$error"
grep -Fq -- '< n}' <<<"$error"
grep -Fq -- '< n - 1}' <<<"$error"
grep -Fq -- '= 4 ∧' <<<"$error"
grep -Fq -- '= 5 ∧' <<<"$error"
grep -Fq -- '}) + 1' <<<"$error"
grep -Fq -- '}) + 0' <<<"$error"
grep -Fq -- '≠ 1' <<<"$error"
grep -Fq -- '≠ 2' <<<"$error"
grep -Fq -- 'u + v ∧' <<<"$error"
grep -Fq -- 'u + v + 1 ∧' <<<"$error"
grep -Fq -- 'r ≠ 1' <<<"$error"
grep -Fq -- 'r ≠ 0' <<<"$error"
grep -Fq -- '8 ≤ Module' <<<"$error"
grep -Fq -- '7 ≤ Module' <<<"$error"
grep -Fq -- '5 ≤ r' <<<"$error"
grep -Fq -- '4 ≤ r' <<<"$error"
grep -Fq -- '= 21 ∧' <<<"$error"
grep -Fq -- '= 22 ∧' <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('j + 1', 'j - 1'), ('≤ 2 * (', '≤ 1 * ('), ('↑n ^ 2 - a', '↑n ^ 2 - 2 * a'), ('j + 1', 'j - 1'), ('< n}', '< n - 1}'), ('= 4 ∧', '= 5 ∧'), ('}) + 1', '}) + 0'), ('≠ 1', '≠ 2'), ('u + v ∧', 'u + v + 1 ∧'), ('r ≠ 1', 'r ≠ 0'), ('8 ≤ Module', '7 ≤ Module'), ('5 ≤ r', '4 ≤ r'), ('= 21 ∧', '= 22 ∧')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Thirteen negative type checks passed."

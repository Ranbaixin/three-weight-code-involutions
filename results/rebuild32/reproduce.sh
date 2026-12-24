#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build RecoverySolution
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
lake env leanchecker --verbose Mass32Geometry
lake env leanchecker --verbose Design32
lake env leanchecker --verbose Deep32Fibres
lake env leanchecker --verbose Hyper32Defs
lake env leanchecker --verbose Hyper32Base
lake env leanchecker --verbose Hyper32Swap
lake env leanchecker --verbose Hyper32Iso
lake env leanchecker --verbose DesignSpan32
lake env leanchecker --verbose Deep32
lake env leanchecker --verbose Hyper32Rep
lake env leanchecker --verbose Hit32Defs
lake env leanchecker --verbose Hit32Words
lake env leanchecker --verbose Hit32Mask
lake env leanchecker --verbose Hit32Check0
lake env leanchecker --verbose Hit32Check1
lake env leanchecker --verbose Hit32Check2
lake env leanchecker --verbose Hit32Check3
lake env leanchecker --verbose Hit32Geometry
lake env leanchecker --verbose Hit32
lake env leanchecker --verbose Hyper32Encoder
lake env leanchecker --verbose Hyper32Sample0
lake env leanchecker --verbose Hyper32Sample1
lake env leanchecker --verbose Hyper32Sample2
lake env leanchecker --verbose Hyper32Sample3
lake env leanchecker --verbose Hyper32Sample4
lake env leanchecker --verbose Hyper32Values
lake env leanchecker --verbose Hyper32GraphBase
lake env leanchecker --verbose Hyper32GraphCount
lake env leanchecker --verbose Hyper32Graph310
lake env leanchecker --verbose Hyper32Graph311
lake env leanchecker --verbose Hyper32Graph510
lake env leanchecker --verbose Hyper32Graph511
lake env leanchecker --verbose Hyper32Graph301
lake env leanchecker --verbose Hyper32Graph
lake env leanchecker --verbose Hyper32MassFlags
lake env leanchecker --verbose Hyper32MassBound
lake env leanchecker --verbose Hyper32Mass
lake env leanchecker --verbose Hyper32MassTransfer
lake env leanchecker --verbose Hyper32Fill
lake env leanchecker --verbose Hyper32Class
lake env leanchecker --verbose Hyper32MassLayer
lake env leanchecker --verbose Hyper32Counts
lake env leanchecker --verbose Peer32Incidence
lake env leanchecker --verbose Peer32Degree
lake env leanchecker --verbose Peer32Generators
lake env leanchecker --verbose Peer32Action
lake env leanchecker --verbose Peer32Swap
lake env leanchecker --verbose Peer32Cross
lake env leanchecker --verbose Rebuild32SpanSlice
lake env leanchecker --verbose Rebuild32Span
lake env leanchecker --verbose Rebuild32FlagsMove
lake env leanchecker --verbose Rebuild32Flags
lake env leanchecker --verbose Rebuild32Across
lake env leanchecker --verbose Rebuild32AcrossMeet
lake env leanchecker --verbose Rebuild32Frame
lake env leanchecker --verbose Rebuild32Split
lake env leanchecker --verbose Rebuild32Edges
lake env leanchecker --verbose Rebuild32Diagram
lake env leanchecker --verbose Rebuild32Construct
lake env leanchecker --verbose Rebuild32Fibre
lake env leanchecker --verbose Rebuild32Switch
lake env leanchecker --verbose Rebuild32Number
lake env leanchecker --verbose Rebuild32Group
lake env leanchecker --verbose Rebuild32Designs
lake env leanchecker --verbose Rebuild32Two
lake env leanchecker --verbose Rebuild32Q2Bits
lake env leanchecker --verbose Rebuild32Tally
lake env leanchecker --verbose Rebuild32Invariant
lake env leanchecker --verbose Rebuild32Cells
lake env leanchecker --verbose Rebuild32Count
lake env leanchecker --verbose Rebuild32Q2Check30
lake env leanchecker --verbose Rebuild32Q2Check31
lake env leanchecker --verbose Rebuild32Q2Check32
lake env leanchecker --verbose Rebuild32Q2Check33
lake env leanchecker --verbose Rebuild32Q2Check34
lake env leanchecker --verbose Rebuild32Q2Check35
lake env leanchecker --verbose Rebuild32Q2Check36
lake env leanchecker --verbose Rebuild32Q2Check37
lake env leanchecker --verbose Rebuild32Q2Check38
lake env leanchecker --verbose Rebuild32Q2Check39
lake env leanchecker --verbose Rebuild32Q2Check50
lake env leanchecker --verbose Rebuild32Q2Check51
lake env leanchecker --verbose Rebuild32Q2Check52
lake env leanchecker --verbose Rebuild32Q2Check53
lake env leanchecker --verbose Rebuild32Q2Check54
lake env leanchecker --verbose Rebuild32Q2Check55
lake env leanchecker --verbose Rebuild32Q2Check56
lake env leanchecker --verbose Rebuild32Q2Check57
lake env leanchecker --verbose Rebuild32Q2Check58
lake env leanchecker --verbose Rebuild32Q2Check59
lake env leanchecker --verbose Rebuild32Four
lake env leanchecker --verbose Rebuild32CosetBase
lake env leanchecker --verbose Rebuild32CosetWeights
lake env leanchecker --verbose Rebuild32CosetCount
lake env leanchecker --verbose Rebuild32Coset
lake env leanchecker --verbose Fold32Moment
lake env leanchecker --verbose Fold32Rank
lake env leanchecker --verbose Fold32Boundary
lake env leanchecker --verbose Fold32Recognition
lake env leanchecker --verbose Fold32Counts
lake env leanchecker --verbose Fold32
lake env leanchecker --verbose Fold32Cross
lake env leanchecker --verbose Fold32Shear
lake env leanchecker --verbose Fold32Sharp
lake env leanchecker --verbose Fold32Odd
lake env leanchecker --verbose RecoverySolution
lake env lean RecoveryChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import RecoverySolution
#print axioms ThreeWeight.Recovery.character_test
#print axioms ThreeWeight.Recovery.odd_failure
#print axioms ThreeWeight.Recovery.criterion
#print axioms ThreeWeight.Recovery.recognition
#print axioms ThreeWeight.Recovery.strict_cutoff
#print axioms ThreeWeight.Recovery.strict_distance
#print axioms ThreeWeight.Recovery.span
#print axioms ThreeWeight.Recovery.dimension
#print axioms ThreeWeight.Recovery.classification
#print axioms ThreeWeight.Recovery.scalar_test
#print axioms ThreeWeight.Recovery.spectrum
#print axioms ThreeWeight.Recovery.realization
#print axioms ThreeWeight.Recovery.inequivalent
#print axioms ThreeWeight.Recovery.multiplicity
#print axioms ThreeWeight.Recovery.parent_count
#print axioms ThreeWeight.Recovery.unique_mass
#print axioms ThreeWeight.Recovery.ambiguous_mass
#print axioms ThreeWeight.Recovery.span_cover
#print axioms ThreeWeight.Recovery.deep_iff
#print axioms ThreeWeight.Recovery.deep_counts
#print axioms ThreeWeight.Recovery.leaders
#print axioms ThreeWeight.Recovery.all_leaders
#print axioms ThreeWeight.Recovery.zero_case
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.Recovery.character_test', 'ThreeWeight.Recovery.odd_failure', 'ThreeWeight.Recovery.criterion', 'ThreeWeight.Recovery.recognition', 'ThreeWeight.Recovery.strict_cutoff', 'ThreeWeight.Recovery.strict_distance', 'ThreeWeight.Recovery.span', 'ThreeWeight.Recovery.dimension', 'ThreeWeight.Recovery.classification', 'ThreeWeight.Recovery.scalar_test', 'ThreeWeight.Recovery.spectrum', 'ThreeWeight.Recovery.realization', 'ThreeWeight.Recovery.inequivalent', 'ThreeWeight.Recovery.multiplicity', 'ThreeWeight.Recovery.parent_count', 'ThreeWeight.Recovery.unique_mass', 'ThreeWeight.Recovery.ambiguous_mass', 'ThreeWeight.Recovery.span_cover', 'ThreeWeight.Recovery.deep_iff', 'ThreeWeight.Recovery.deep_counts', 'ThreeWeight.Recovery.leaders', 'ThreeWeight.Recovery.all_leaders', 'ThreeWeight.Recovery.zero_case']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 23
test "$(grep -ic "error:" <<<"$error")" = 23
grep -Fq -- '= k ∧' <<<"$error"
grep -Fq -- '= k + 1 ∧' <<<"$error"
grep -Fq -- 'energy D = 32' <<<"$error"
grep -Fq -- 'energy D = 33' <<<"$error"
grep -Fq -- 31744 <<<"$error"
grep -Fq -- 31745 <<<"$error"
grep -Fq -- 33792 <<<"$error"
grep -Fq -- 33793 <<<"$error"
grep -Fq -- '= 33792' <<<"$error"
grep -Fq -- '= 33791' <<<"$error"
grep -Fq -- '= 31744' <<<"$error"
grep -Fq -- '= 31742' <<<"$error"
grep -Fq -- '% 2 = 0' <<<"$error"
grep -Fq -- '% 2 = 1' <<<"$error"
grep -Fq -- 'else 9' <<<"$error"
grep -Fq -- 'else 8' <<<"$error"
grep -Fq -- 'Fin 19' <<<"$error"
grep -Fq -- 'Fin 18' <<<"$error"
grep -Fq -- '= q D' <<<"$error"
grep -Fq -- '≠ q D' <<<"$error"
grep -Fq -- '∃ i, row' <<<"$error"
grep -Fq -- '∀ (i : Fin 19), row' <<<"$error"
grep -Fq -- '∃ C, row' <<<"$error"
grep -Fq -- '∀ (C : Code 32), row' <<<"$error"
grep -Fq -- 10050 <<<"$error"
grep -Fq -- 10051 <<<"$error"
grep -Fq -- 'then 2' <<<"$error"
grep -Fq -- 'then 3' <<<"$error"
grep -Fq -- '= parents C' <<<"$error"
grep -Fq -- '≠ parents C' <<<"$error"
grep -Fq -- 994 <<<"$error"
grep -Fq -- 993 <<<"$error"
grep -Fq -- 1023 <<<"$error"
grep -Fq -- 1024 <<<"$error"
grep -Fq -- '≤ 13' <<<"$error"
grep -Fq -- '≤ 12' <<<"$error"
grep -Fq -- 'y ∉ H C' <<<"$error"
grep -Fq -- 'y ∈ H C' <<<"$error"
grep -Fq -- 512 <<<"$error"
grep -Fq -- 513 <<<"$error"
grep -Fq -- 'then 152' <<<"$error"
grep -Fq -- 'then 151' <<<"$error"
grep -Fq -- 'countAt C 13' <<<"$error"
grep -Fq -- 'countAt C 12' <<<"$error"
grep -Fq -- 1024 <<<"$error"
grep -Fq -- 1023 <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('= k ∧', '= k + 1 ∧'), ('energy D = 32', 'energy D = 33'), ('31744', '31745'), ('33792', '33793'), ('= 33792', '= 33791'), ('= 31744', '= 31742'), ('% 2 = 0', '% 2 = 1'), ('else 9', 'else 8'), ('Fin 19', 'Fin 18'), ('= q D', '≠ q D'), ('∃ i, row', '∀ (i : Fin 19), row'), ('∃ C, row', '∀ (C : Code 32), row'), ('10050', '10051'), ('then 2', 'then 3'), ('= parents C', '≠ parents C'), ('994', '993'), ('1023', '1024'), ('≤ 13', '≤ 12'), ('y ∉ H C', 'y ∈ H C'), ('512', '513'), ('then 152', 'then 151'), ('countAt C 13', 'countAt C 12'), ('1024', '1023')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Twenty-three negative type checks passed."

#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build LayersSolution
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
lake env leanchecker --verbose Mass32Defs
lake env leanchecker --verbose Mass32Geometry
lake env leanchecker --verbose Mass32Rooted
lake env leanchecker --verbose Mass32Incidence
lake env leanchecker --verbose Mass32Moments
lake env leanchecker --verbose Mass32Parity
lake env leanchecker --verbose Mass32Layers
lake env leanchecker --verbose Mass32Tuples
lake env leanchecker --verbose Design32
lake env leanchecker --verbose Mass32
lake env leanchecker --verbose Odd32Bits
lake env leanchecker --verbose Odd32Cover
lake env leanchecker --verbose Odd32Frame
lake env leanchecker --verbose Odd32Test
lake env leanchecker --verbose Odd32Check3
lake env leanchecker --verbose Odd32Check5
lake env leanchecker --verbose Odd32
lake env leanchecker --verbose Deep32Fibres
lake env leanchecker --verbose Deep32Profile
lake env leanchecker --verbose Deep32Base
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
lake env leanchecker --verbose Hyper32Sample5
lake env leanchecker --verbose Hyper32Edge
lake env leanchecker --verbose Hyper32MassLayer
lake env leanchecker --verbose Hyper32Counts
lake env leanchecker --verbose Hyper32MassLabels
lake env leanchecker --verbose Hyper32MassMove
lake env leanchecker --verbose Hyper32MassJoint
lake env leanchecker --verbose Hyper32MassAll
lake env leanchecker --verbose Hyper32Catalogue
lake env leanchecker --verbose LayersEnvelope
lake env leanchecker --verbose Peer32Incidence
lake env leanchecker --verbose Peer32Degree
lake env leanchecker --verbose LayersSolution
lake env lean LayersChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import LayersSolution
#print axioms ThreeWeight.Layers.Design32.point_design
#print axioms ThreeWeight.Layers.Design32.pair_design
#print axioms ThreeWeight.Layers.Design32.triple_design
#print axioms ThreeWeight.Layers.Design32.intersection_numbers
#print axioms ThreeWeight.Layers.Design32.split12_count
#print axioms ThreeWeight.Layers.Design32.split16_count
#print axioms ThreeWeight.Layers.Design32.split20_count
#print axioms ThreeWeight.Layers.Design32.span_minimum
#print axioms ThreeWeight.Layers.Mass32.nearest_counts
#print axioms ThreeWeight.Layers.Odd32.all_odd
#print axioms ThreeWeight.Layers.Deep32.distribution
#print axioms ThreeWeight.Layers.Deep32.quotient_counts
#print axioms ThreeWeight.Layers.Deep32.deepest
#print axioms ThreeWeight.Layers.Deep32.deepest_count
#print axioms ThreeWeight.Layers.Hit32.joint_count
#print axioms ThreeWeight.Layers.Hit32.complete
#print axioms ThreeWeight.Layers.Hit32.spectrum
#print axioms ThreeWeight.Layers.Hit32.zero_criterion
#print axioms ThreeWeight.Layers.Hyper32.all_hyperplanes
#print axioms ThreeWeight.Layers.Hyper32.cover_bound
#print axioms ThreeWeight.Layers.Hyper32.extendible
#print axioms ThreeWeight.Layers.Hyper32.no_constant
#print axioms ThreeWeight.Layers.Hyper32.one_or_two
#print axioms ThreeWeight.Layers.Hyper32.five_classes
#print axioms ThreeWeight.Layers.Hyper32.nine_classes
#print axioms ThreeWeight.Layers.Hyper32.classification
#print axioms ThreeWeight.Layers.Hyper32.catalogue
#print axioms ThreeWeight.Layers.Hyper32.labelled
#print axioms ThreeWeight.Layers.Hyper32.boundary
#print axioms ThreeWeight.Layers.Peer32.degrees
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.Layers.Design32.point_design', 'ThreeWeight.Layers.Design32.pair_design', 'ThreeWeight.Layers.Design32.triple_design', 'ThreeWeight.Layers.Design32.intersection_numbers', 'ThreeWeight.Layers.Design32.split12_count', 'ThreeWeight.Layers.Design32.split16_count', 'ThreeWeight.Layers.Design32.split20_count', 'ThreeWeight.Layers.Design32.span_minimum', 'ThreeWeight.Layers.Mass32.nearest_counts', 'ThreeWeight.Layers.Odd32.all_odd', 'ThreeWeight.Layers.Deep32.distribution', 'ThreeWeight.Layers.Deep32.quotient_counts', 'ThreeWeight.Layers.Deep32.deepest', 'ThreeWeight.Layers.Deep32.deepest_count', 'ThreeWeight.Layers.Hit32.joint_count', 'ThreeWeight.Layers.Hit32.complete', 'ThreeWeight.Layers.Hit32.spectrum', 'ThreeWeight.Layers.Hit32.zero_criterion', 'ThreeWeight.Layers.Hyper32.all_hyperplanes', 'ThreeWeight.Layers.Hyper32.cover_bound', 'ThreeWeight.Layers.Hyper32.extendible', 'ThreeWeight.Layers.Hyper32.no_constant', 'ThreeWeight.Layers.Hyper32.one_or_two', 'ThreeWeight.Layers.Hyper32.five_classes', 'ThreeWeight.Layers.Hyper32.nine_classes', 'ThreeWeight.Layers.Hyper32.classification', 'ThreeWeight.Layers.Hyper32.catalogue', 'ThreeWeight.Layers.Hyper32.labelled', 'ThreeWeight.Layers.Hyper32.boundary', 'ThreeWeight.Layers.Peer32.degrees']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 30
test "$(grep -ic "error:" <<<"$error")" = 30
grep -Fq -- '= 186' <<<"$error"
grep -Fq -- '= 187' <<<"$error"
grep -Fq -- '= 66' <<<"$error"
grep -Fq -- '= 67' <<<"$error"
grep -Fq -- '= 22' <<<"$error"
grep -Fq -- '= 23' <<<"$error"
grep -Fq -- '= 255' <<<"$error"
grep -Fq -- '= 256' <<<"$error"
grep -Fq -- '= 180' <<<"$error"
grep -Fq -- '= 179' <<<"$error"
grep -Fq -- '= 120' <<<"$error"
grep -Fq -- '= 119' <<<"$error"
grep -Fq -- '= 60' <<<"$error"
grep -Fq -- '= 61' <<<"$error"
grep -Fq -- ' = D' <<<"$error"
grep -Fq -- ' ≠ D' <<<"$error"
grep -Fq -- 492528 <<<"$error"
grep -Fq -- 492529 <<<"$error"
grep -Fq -- '  OddBound D' <<<"$error"
grep -Fq -- '¬OddBound D' <<<"$error"
grep -Fq -- '≤ 8' <<<"$error"
grep -Fq -- '≤ 7' <<<"$error"
grep -Fq -- 842208 <<<"$error"
grep -Fq -- 842209 <<<"$error"
grep -Fq -- 'y + ones ∈ C' <<<"$error"
grep -Fq -- 'y ∈ C' <<<"$error"
grep -Fq -- '= 1024' <<<"$error"
grep -Fq -- '= 2048' <<<"$error"
grep -Fq -- 'y + ones) 10' <<<"$error"
grep -Fq -- 'y + ones) 11' <<<"$error"
grep -Fq -- 'transversals C = transversals E' <<<"$error"
grep -Fq -- 'transversals C ≠ transversals E' <<<"$error"
grep -Fq -- '= 1085' <<<"$error"
grep -Fq -- '= 1084' <<<"$error"
grep -Fq -- '930 ≤' <<<"$error"
grep -Fq -- '931 ≤' <<<"$error"
grep -Fq -- '= 2047' <<<"$error"
grep -Fq -- '= 2048' <<<"$error"
grep -Fq -- '≤ 12' <<<"$error"
grep -Fq -- '≤ 11' <<<"$error"
grep -Fq -- 'layer C y 12' <<<"$error"
grep -Fq -- 'layer C y 11' <<<"$error"
grep -Fq -- 'layer C y 12' <<<"$error"
grep -Fq -- 'layer C y 10' <<<"$error"
grep -Fq -- '= 2' <<<"$error"
grep -Fq -- '= 3' <<<"$error"
grep -Fq -- 'Fin 5' <<<"$error"
grep -Fq -- 'Fin 6' <<<"$error"
grep -Fq -- '! i, Equivalent' <<<"$error"
grep -Fq -- '! i, ¬Equivalent' <<<"$error"
grep -Fq -- 'transversals C = transversals E' <<<"$error"
grep -Fq -- 'transversals C ≠ transversals E' <<<"$error"
grep -Fq -- '  ∃! i,' <<<"$error"
grep -Fq -- '¬∃! i,' <<<"$error"
grep -Fq -- '= 3567' <<<"$error"
grep -Fq -- '= 3566' <<<"$error"
grep -Fq -- '= 272' <<<"$error"
grep -Fq -- '= 270' <<<"$error"
grep -Fq -- '= 496' <<<"$error"
grep -Fq -- '= 497' <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('= 186', '= 187'), ('= 66', '= 67'), ('= 22', '= 23'), ('= 255', '= 256'), ('= 180', '= 179'), ('= 120', '= 119'), ('= 60', '= 61'), (' = D', ' ≠ D'), ('492528', '492529'), ('\n  OddBound D', '¬OddBound D'), ('≤ 8', '≤ 7'), ('842208', '842209'), ('y + ones ∈ C', 'y ∈ C'), ('= 1024', '= 2048'), ('y + ones) 10', 'y + ones) 11'), ('transversals C = transversals E', 'transversals C ≠ transversals E'), ('= 1085', '= 1084'), ('930 ≤', '931 ≤'), ('= 2047', '= 2048'), ('≤ 12', '≤ 11'), ('layer C y 12', 'layer C y 11'), ('layer C y 12', 'layer C y 10'), ('= 2', '= 3'), ('Fin 5', 'Fin 6'), ('! i, Equivalent', '! i, ¬Equivalent'), ('transversals C = transversals E', 'transversals C ≠ transversals E'), ('\n  ∃! i,', '¬∃! i,'), ('= 3567', '= 3566'), ('= 272', '= 270'), ('= 496', '= 497')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Thirty negative type checks passed."

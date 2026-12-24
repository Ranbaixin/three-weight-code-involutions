#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build GeometrySolution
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
lake env leanchecker --verbose Design32
lake env leanchecker --verbose Odd32Bits
lake env leanchecker --verbose Odd32Cover
lake env leanchecker --verbose Odd32Frame
lake env leanchecker --verbose Odd32Test
lake env leanchecker --verbose Deep32Fibres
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
lake env leanchecker --verbose Hyper32MassLayer
lake env leanchecker --verbose Hyper32Counts
lake env leanchecker --verbose Peer32Incidence
lake env leanchecker --verbose Peer32Degree
lake env leanchecker --verbose Peer32Generators
lake env leanchecker --verbose Peer32Action
lake env leanchecker --verbose Peer32Swap
lake env leanchecker --verbose Peer32Cross
lake env leanchecker --verbose Peer32Walk
lake env leanchecker --verbose Peer32LinearBase
lake env leanchecker --verbose Peer32LinearShears
lake env leanchecker --verbose Peer32LinearRoute
lake env leanchecker --verbose Peer32LinearChain
lake env leanchecker --verbose Peer32Linear
lake env leanchecker --verbose Peer32MetricH
lake env leanchecker --verbose Peer32MetricPath
lake env leanchecker --verbose Peer32MetricFast
lake env leanchecker --verbose Peer32Neighbours
lake env leanchecker --verbose Peer32Chart
lake env leanchecker --verbose Peer32Square
lake env leanchecker --verbose Peer32Polar
lake env leanchecker --verbose Peer32Path
lake env leanchecker --verbose Peer32Across
lake env leanchecker --verbose Peer32Size
lake env leanchecker --verbose Peer32Poles
lake env leanchecker --verbose Peer32Mirror
lake env leanchecker --verbose Peer32Arcs
lake env leanchecker --verbose Peer32Stars
lake env leanchecker --verbose Peer32Thin
lake env leanchecker --verbose Peer32Circulant
lake env leanchecker --verbose Peer32StarAction
lake env leanchecker --verbose Peer32Propagation
lake env leanchecker --verbose Peer32Dilation
lake env leanchecker --verbose Peer32Rigidity
lake env leanchecker --verbose Peer32Symmetries
lake env leanchecker --verbose Peer32All
lake env leanchecker --verbose Peer32MetricPoly
lake env leanchecker --verbose Peer32MetricPacked
lake env leanchecker --verbose Peer32MetricBasis
lake env leanchecker --verbose Peer32MetricTag
lake env leanchecker --verbose Peer32MetricDistinct
lake env leanchecker --verbose Peer32MetricCount
lake env leanchecker --verbose Peer32MetricCert
lake env leanchecker --verbose Peer32MetricBlock0
lake env leanchecker --verbose Peer32MetricBlock85
lake env leanchecker --verbose Peer32MetricBlock170
lake env leanchecker --verbose Peer32MetricBlock255
lake env leanchecker --verbose Peer32MetricBlock340
lake env leanchecker --verbose Peer32MetricTable
lake env leanchecker --verbose Peer32Metric
lake env leanchecker --verbose Peer32First
lake env leanchecker --verbose Peer32Separation
lake env leanchecker --verbose Peer32Distance
lake env leanchecker --verbose Peer32CoreDefs
lake env leanchecker --verbose Peer32CoreBits
lake env leanchecker --verbose Peer32CoreTrans
lake env leanchecker --verbose Peer32Core
lake env leanchecker --verbose Peer32Component
lake env leanchecker --verbose Peer32Twin
lake env leanchecker --verbose Peer32Colour
lake env leanchecker --verbose Peer32CoreEdge
lake env leanchecker --verbose Peer32Seven
lake env leanchecker --verbose Peer32Corners
lake env leanchecker --verbose Peer32Reverse
lake env leanchecker --verbose Peer32Shell
lake env leanchecker --verbose Peer32Profile
lake env leanchecker --verbose Peer32NearPath
lake env leanchecker --verbose Peer32NearOrbits
lake env leanchecker --verbose Peer32NearCard
lake env leanchecker --verbose Peer32NearSegment
lake env leanchecker --verbose Peer32NearStep
lake env leanchecker --verbose Peer32NearExact
lake env leanchecker --verbose Peer32NearData
lake env leanchecker --verbose Peer32NearSmall
lake env leanchecker --verbose Peer32NearA3R0
lake env leanchecker --verbose Peer32NearT3R0
lake env leanchecker --verbose Peer32NearT3R9
lake env leanchecker --verbose Peer32NearT3R18
lake env leanchecker --verbose Peer32NearT3R27
lake env leanchecker --verbose Peer32NearT3R36
lake env leanchecker --verbose Peer32NearT3R45
lake env leanchecker --verbose Peer32NearA4R0
lake env leanchecker --verbose Peer32NearA4R76
lake env leanchecker --verbose Peer32NearA4R152
lake env leanchecker --verbose Peer32NearA4R228
lake env leanchecker --verbose Peer32NearAssemble
lake env leanchecker --verbose Peer32Near
lake env leanchecker --verbose Peer32Overlap
lake env leanchecker --verbose Peer32OverlapData
lake env leanchecker --verbose Peer32OverlapCount
lake env leanchecker --verbose Peer32SecondSplit
lake env leanchecker --verbose GeometrySolution
lake env lean GeometryChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import GeometrySolution
#print axioms ThreeWeight.Geometry.inhabited_graph
#print axioms ThreeWeight.Geometry.swap_criterion
#print axioms ThreeWeight.Geometry.within_components
#print axioms ThreeWeight.Geometry.connected
#print axioms ThreeWeight.Geometry.bipartite
#print axioms ThreeWeight.Geometry.core_chart
#print axioms ThreeWeight.Geometry.core_size
#print axioms ThreeWeight.Geometry.core_weight
#print axioms ThreeWeight.Geometry.component_core
#print axioms ThreeWeight.Geometry.core_within
#print axioms ThreeWeight.Geometry.part_count
#print axioms ThreeWeight.Geometry.arcs
#print axioms ThreeWeight.Geometry.diameter_bound
#print axioms ThreeWeight.Geometry.opposite_vertex
#print axioms ThreeWeight.Geometry.opposite_iff
#print axioms ThreeWeight.Geometry.opposite_across
#print axioms ThreeWeight.Geometry.meet_far
#print axioms ThreeWeight.Geometry.reverse_edge
#print axioms ThreeWeight.Geometry.symmetry_count
#print axioms ThreeWeight.Geometry.coordinate_iff
#print axioms ThreeWeight.Geometry.distance_profile
#print axioms ThreeWeight.Geometry.second_split
#print axioms ThreeWeight.Geometry.unequal_intersections
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['ThreeWeight.Geometry.inhabited_graph', 'ThreeWeight.Geometry.swap_criterion', 'ThreeWeight.Geometry.within_components', 'ThreeWeight.Geometry.connected', 'ThreeWeight.Geometry.bipartite', 'ThreeWeight.Geometry.core_chart', 'ThreeWeight.Geometry.core_size', 'ThreeWeight.Geometry.core_weight', 'ThreeWeight.Geometry.component_core', 'ThreeWeight.Geometry.core_within', 'ThreeWeight.Geometry.part_count', 'ThreeWeight.Geometry.arcs', 'ThreeWeight.Geometry.diameter_bound', 'ThreeWeight.Geometry.opposite_vertex', 'ThreeWeight.Geometry.opposite_iff', 'ThreeWeight.Geometry.opposite_across', 'ThreeWeight.Geometry.meet_far', 'ThreeWeight.Geometry.reverse_edge', 'ThreeWeight.Geometry.symmetry_count', 'ThreeWeight.Geometry.coordinate_iff', 'ThreeWeight.Geometry.distance_profile', 'ThreeWeight.Geometry.second_split', 'ThreeWeight.Geometry.unequal_intersections']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 23
test "$(grep -ic "error:" <<<"$error")" = 23
grep -Fq -- 'Across D E' <<<"$error"
grep -Fq -- 'Across D D' <<<"$error"
grep -Fq -- 'i ≠ j' <<<"$error"
grep -Fq -- 'i = j' <<<"$error"
grep -Fq -- '↔ Equivalent' <<<"$error"
grep -Fq -- '↔ ¬Equivalent' <<<"$error"
grep -Fq -- 'ReflTransGen Adj' <<<"$error"
grep -Fq -- 'ReflTransGen Within' <<<"$error"
grep -Fq -- 'f D ≠ f E' <<<"$error"
grep -Fq -- 'f D = f E' <<<"$error"
grep -Fq -- '∈ flat' <<<"$error"
grep -Fq -- '∉ flat' <<<"$error"
grep -Fq -- '= 64' <<<"$error"
grep -Fq -- '= 32' <<<"$error"
grep -Fq -- '= 16' <<<"$error"
grep -Fq -- '= 12' <<<"$error"
grep -Fq -- 'Core D = Core E' <<<"$error"
grep -Fq -- 'Core D ≠ Core E' <<<"$error"
grep -Fq -- '= 32' <<<"$error"
grep -Fq -- '= 64' <<<"$error"
grep -Fq -- '= 129024' <<<"$error"
grep -Fq -- '= 64512' <<<"$error"
grep -Fq -- 'f E = V' <<<"$error"
grep -Fq -- 'f E ≠ V' <<<"$error"
grep -Fq -- '≤ 7' <<<"$error"
grep -Fq -- '≤ 6' <<<"$error"
grep -Fq -- 'Shell 7' <<<"$error"
grep -Fq -- 'Shell 6' <<<"$error"
grep -Fq -- 'groupOf D =' <<<"$error"
grep -Fq -- 'groupOf D ≠' <<<"$error"
grep -Fq -- '¬Equivalent D E' <<<"$error"
grep -Fq -- '∧ Equivalent D E' <<<"$error"
grep -Fq -- '= Core D' <<<"$error"
grep -Fq -- '≠ Core D' <<<"$error"
grep -Fq -- 'Shell 5' <<<"$error"
grep -Fq -- 'Shell 1' <<<"$error"
grep -Fq -- '= 19998720' <<<"$error"
grep -Fq -- '= 9999360' <<<"$error"
grep -Fq -- 'Carries C (f C)' <<<"$error"
grep -Fq -- 'Carries C D' <<<"$error"
grep -Fq -- '= 56265' <<<"$error"
grep -Fq -- '= 56266' <<<"$error"
grep -Fq -- 'overlap D E = 1 } = 310' <<<"$error"
grep -Fq -- 'overlap D E = 1 } = 311' <<<"$error"
grep -Fq -- '¬∃' <<<"$error"
grep -Fq -- '  ∃' <<<"$error"
python3 - "$error" <<'PY'
import sys
tests = [('Across D E', 'Across D D'), ('i ≠ j', 'i = j'), ('↔ Equivalent', '↔ ¬Equivalent'), ('ReflTransGen Adj', 'ReflTransGen Within'), ('f D ≠ f E', 'f D = f E'), ('∈ flat', '∉ flat'), ('= 64', '= 32'), ('= 16', '= 12'), ('Core D = Core E', 'Core D ≠ Core E'), ('= 32', '= 64'), ('= 129024', '= 64512'), ('f E = V', 'f E ≠ V'), ('≤ 7', '≤ 6'), ('Shell 7', 'Shell 6'), ('groupOf D =', 'groupOf D ≠'), ('¬Equivalent D E', '∧ Equivalent D E'), ('= Core D', '≠ Core D'), ('Shell 5', 'Shell 1'), ('= 19998720', '= 9999360'), ('Carries C (f C)', 'Carries C D'), ('= 56265', '= 56266'), ('overlap D E = 1 } = 310', 'overlap D E = 1 } = 311'), ('¬∃', '\n  ∃')]
problems = sys.argv[1].split("error: Type mismatch")[1:]
if len(problems) != len(tests):
    raise SystemExit("Unexpected number of type mismatches")
for i, (problem, (real, wrong)) in enumerate(zip(problems, tests), 1):
    actual, sep, expected = problem.partition("but is expected to have type")
    if not sep or real not in actual or wrong not in expected or real in expected:
        raise SystemExit(f"Unexpected type mismatch at test {i}")
PY
printf "%s\n" "Twenty-three negative type checks passed."

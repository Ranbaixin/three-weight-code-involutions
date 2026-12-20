# Sharp dimensions and fixed subcodes at length 48

Research manuscript and reproducibility note · 20 December 2026

**Abstract.** A binary length-48 linear code whose nonzero weights lie in $\{20,24,28\}$ has dimension at most eight if some coordinate automorphism has a common minimal cycle length greater than one. This holds with zero and repeated columns. A projective example realizes all three weights and attains equality. A related doubly even self-complementary problem with a fixed-point-free order-three symmetry has maximum dimension nine. For arbitrary automorphisms we derive two bounds relating the fixed subcode to the number of moved positions.

## Results and proofs

1. [Common cycles and attainment](PROOF.md) gives the signed moments, parity obstruction, order-three reduction, both autocorrelation arguments, generator and self-complementary consequence.
2. [Arbitrary cycle types](MOTION.md) proves a bound on cubic signs and the two fixed-code inequalities. It does not require the classification of cubic forms.
3. [Known parameters](https://doi.org/10.1007/s10623-022-01118-z) include at least 86 projective eight-dimensional types. The dimension-nine row in Table 1 is stated without symmetry. The generator here establishes attainment with a prescribed permutation. No increase in the number of known types is claimed. [Freibert and Kim](https://arxiv.org/pdf/1203.1527#page=16) discuss self-complementary subcodes with a specified parent. Our self-complementary theorem fixes the cycle type and allows arbitrary parents.

The [separate projective study](https://github.com/Ranbaixin/three-weight-code-involutions/blob/9576e472d153302edf0e0860f857b7613d7ff455/UNRESTRICTED.md) uses finite computations to address the no-symmetry case with distinct nonzero columns. The formal results here use only the signed-moment proofs and the explicit generator. OpenAI Codex contributed to the proofs, code and automated checks under the maintainer's direction. No independent human referee report is claimed.

## Verify these results

Use the manifest and Lean 4.35.0 on Linux. The comparison commands require working user namespaces for the external kernels.

```sh
lake exe cache get
lake build +UniformSolution +MotionSolution
lake env leanchecker --verbose CodeSpec Moments Involutions Solution Reduction Quadratic Fixed ExcludeEight Correlation ExcludeTwo Witness Cycles Maximum Projective AdjoinOnes SelfComplementary Motion UniformSolution MotionSolution
lake env lean --stdin < research-audit.lean
lake comparator --config=uniform-comparator.json
lake comparator --config=motion-comparator.json
```

The eight uniform roots listed in [the uniform configuration](uniform-comparator.json) include the exact target `ThreeWeight.maximum_including_zero_columns`. The full-support statement alone omits some inputs. [The second configuration](motion-comparator.json) compares `ThreeWeight.large_motion`. Each challenge has statement placeholders. The solution import graphs exclude all challenge modules. The default metadata, comparator and submission workflow at this commit refer to the earlier involution theorem. Do not use them for these targets.

Local checks used targeted exports of the same roots, Lean kernel replay and transitive axiom inspection. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`. Con-ron in verified mode accepted 15,188 declarations for common cycles and 13,318 for motion. NanoDa and the default kernel also accepted each export. Wrong signatures for the dimension, missing symmetry, wrong witness rank and a changed motion threshold failed type-checking. A column swap preserved the weight distribution but broke the prescribed rotation. Rejecting a changed threshold tests statement matching and does not establish its mathematical negation.

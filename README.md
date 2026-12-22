# Six positions on an affine plane in dimension eight

For binary linear codes of dimension eight and length 48 with nonzero weights in {20,24,28}, at most six coordinate positions have their labels on any affine plane. Positions are counted with multiplicity, including zero labels. Three anchors specify the plane by the common kernel of their differences. A full-support example attains six.

## Verification

Use the pinned Lean toolchain and Mathlib revision. Run the following commands at the repository root.

~~~sh
lake exe cache get
lake build
lake env leanchecker CodeSpec Moments Energy Cut Derivative Tile CompareSlices SmallDirection Exclude Four Extremal Plane PlaneSolution
~~~

The separate Challenge module deliberately contains specification holes. It is never imported by the proofs. Compare the exported roots listed in comparator.json. The allowed axioms are propext, Classical.choice and Quot.sound. The work used AI-assisted proof development and local machine verification. No claim of priority or registry acceptance is made here.

CodeSpec.lean and Moments.lean are from commit 38ab7fa5e2b6672a8a1fb0cc45fc3fe16574b366. See UPSTREAM-LICENSE for their notice. No additional license is granted here.

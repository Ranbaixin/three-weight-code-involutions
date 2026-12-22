# A fourth moment bound for collisions of binary coordinate forms

For a binary linear code whose nontrivial character sums have magnitude zero or |t|, the fourth moment determines the energy of unordered column-pair sums away from zero. An integer tangent inequality bounds this energy for every integral parameter, with zero and repeated columns permitted.

## Verification

Use the pinned Lean toolchain and Mathlib revision. Run the following commands at the repository root.

~~~sh
lake exe cache get
lake build
lake env leanchecker CodeSpec Moments Universal PairFamily
~~~

The separate Challenge module deliberately contains specification holes. It is never imported by the proofs. Compare the exported roots listed in comparator.json. The allowed axioms are propext, Classical.choice and Quot.sound. The work used AI-assisted proof development and local machine verification. No claim of priority or registry acceptance is made here.

The upstream notice in UPSTREAM-LICENSE applies to the original material from commit 38ab7fa5e2b6672a8a1fb0cc45fc3fe16574b366 (CodeSpec.lean, Moments.lean). No additional license is granted here.

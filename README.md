# The dimension spectrum of complementary divisible binary codes

For positive d at most n and q dividing n, a binary length n code of dimension k with nonzero weights divisible by q in [d,n-d] exists exactly when a code of dimension k+1 containing the all-one vector has nonzero weights divisible by q and minimum distance at least d. This is a statement of existence, not uniqueness of the section.

## Verification

Use the pinned Lean toolchain and Mathlib revision. Run the following commands at the repository root.

~~~sh
lake exe cache get
lake build
lake env leanchecker AdjoinOnes ComplementTransfer ComplementSolution
~~~

The separate Challenge module deliberately contains specification holes. It is never imported by the proofs. Compare the exported roots listed in comparator.json. The allowed axioms are propext, Classical.choice and Quot.sound. The work used AI-assisted proof development and local machine verification. No claim of priority or registry acceptance is made here.

The upstream notice in UPSTREAM-LICENSE applies to the original material from commit 38ab7fa5e2b6672a8a1fb0cc45fc3fe16574b366 (AdjoinOnes.lean). No additional license is granted here.

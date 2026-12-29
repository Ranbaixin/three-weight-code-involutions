# An involution obstruction for binary three-weight codes of length 48

Let $C$ be a full-support binary linear code of length 48 and dimension 9. Assume every nonzero word has weight 20, 24 or 28. **Every involutory coordinate automorphism of $C$ fixes a coordinate.** Consequently a coordinate automorphism cannot have four cycles of length 12, six cycles of length 8, or any uniform positive even cycle length. Projective codes have full support, so the obstruction applies to the projective parameters in Table 1 of Kiermaier, Kurz, Solé, Stoll and Wassermann. The unrestricted existence question is outside the theorem. [Original paper and Table 1](https://doi.org/10.1007/s10623-022-01118-z)

**The unrestricted question.** With the same length and allowed weights, the maximum dimension is 8, even with zero or repeated columns and no symmetry assumption. The [separate Lean proof](https://github.com/Ranbaixin/discrete-theory-proofs/blob/0decb16cb67d56d0f2a0b4017d29713504a1bdb9/TARGETS.md#componentsp1) includes an example attaining all three weights. To reproduce it, use `components/P1` in the [length-48 release](https://github.com/Ranbaixin/discrete-theory-proofs/releases/tag/binary-codes-48-v1.0.0). The argument below establishes the conditional obstruction directly.

## Proof

For a word $x$, write $A(x)=48-2\,\mathrm{wt}(x)$. This is the sum of the 48 signs $(-1)^{x_i}$. Each coordinate is nonzero on some codeword. Translating by such a word cancels the signs in pairs, so the sum of $A(x)$ over $C$ vanishes. At every nonzero word, $A(x)$ is $8$, $0$ or $-8$ and $A(x)^3=64A(x)$. At zero it is 48. Therefore

$$\sum_{x\in C} A(x)^3=48^3-64\cdot48=107520.$$

Expand the cube and interchange the finite sums. Each ordered triple $(i,j,k)$ contributes 512 if $x_i+x_j+x_k=0$ for all $x\in C$, and zero otherwise, by the same character cancellation. There are $107520/512=210$ such ordered triples. Full support forces their three coordinates to be distinct, so they represent 35 weight-three words of the dual.

A coordinate involution permutes these 35 supports. Their odd cardinality gives an invariant support of size three. An involution on three points has a fixed point. The Lean proof works directly with ordered triples. Swapping the first two positions gives an even count for each third position. If an involution fixed no position, it would pair the third positions with equal counts, forcing four to divide 210. For an automorphism with all cycles of length $2m$, its $m$-th power would be precisely such a fixed-point-free involution.

The paper gives the general third weight-moment identities in §2.2. This repository derives the count and the automorphism obstruction directly in Lean. It makes no priority claim for the numerical moment or the symmetry argument. The ordinary optimal-distance entry for binary length 48 and dimension 9 is already exact. [CodeTables entry](https://www.codetables.de/BKLC/BKLC.php?q=2&n=48&k=9)

## Reproduction and scope

With the pinned Lean 4.35.0 and Mathlib revisions, run `lake exe cache get` and `lake build`. The mathematical specifications use an actual submodule over $\mathbf F_2$, its Mathlib dimension, and permutations of the coordinate set. The three comparison targets are displayed in [Challenge.lean](Challenge.lean). [Moments.lean](Moments.lean) and [Involutions.lean](Involutions.lean) prove them. The independent comparator statement has three deliberate placeholders. The solution and its imported proofs contain no placeholders or added axioms.

Two companion modules can be replayed separately.

- [Hamming7.lean](Hamming7.lean) reproduces the classical systematic Hamming code. It proves range dimension 4, minimum distance 3, the weight distribution and coverage of the whole binary 7-cube at radius one. [Hamming (1950)](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x)
- [AdjoinOnes.lean](AdjoinOnes.lean) proves the dimension and distance effects of adjoining the all-one word under a symmetric weight restriction. Its length-40 and length-64 exclusion theorems take the published eleven-dimensional distance upper bounds as explicit hypotheses. The underlying upper bounds have independent literature proofs and are not proved in this repository. [Length 40](https://www.codetables.de/BKLC/BKLC.php?q=2&n=40&k=11) · [Length 64](https://www.codetables.de/BKLC/BKLC.php?q=2&n=64&k=11)

Ranbaixin maintains the project. OpenAI Codex derived the parity argument, implemented the formalization and ran its verification under the maintainer’s direction. The source is available under the MIT license.

# A fifth layer suffices for the finite exclusion

This check starts from the same four layers as [the table reduction](GRIDS.md). It does not use the 88-bit obstructions, the stored certificates or a search over the four remaining layers. All sign coordinates are those of `NormalForm.model`. It gives a second, external check of the last step.

## Compatibility before lifting

Write $S_i$ for the layer of label $2^i$ and $D_i$ for its 4 by 4 table after deleting block i. Take distinct i,j,k. The marginal of $D_i$ at the common block k is that of $D_j$ translated by the two-bit value 3. Indeed, on a frequency with just the k-th block nonzero and equal to a, the model sign is $(-1)^{[a=3]+t_i+t_j}$. On its negative support the ratio between the two high characters is $\chi_a(3)$. This multiplies the Fourier coefficient of one marginal into the other. At zero the two sizes agree. Invert the four characters. `Grid.match_tables` formalizes this argument. It applies before the two missing bits are chosen.

For the run below the zero layer has been minimized under all origins and block permutations including simultaneous bit exchange. For each singleton layer, keep the least translation in its own block. The last stabilizer quotient is optional.

| Size of zero layer | Anchors | Table triples before / after matching | Layer triples before / after matching | Joint rows pass | Last quotient |
|---|---:|---:|---:|---:|---:|
| 2 | 4 | 533 / 5 | 342384 / 12750 | 756 | 198 |
| 4 | 131 | 76 / 5 | 798 / 466 | 195 | 105 |

For the table counts the known projection has been subtracted and negative cells rejected. For the layer counts, use the balance, difference, XOR, translation and single-layer row filters before forming triples. These are two different counts. `GridJoin.py` checks both joins and consumes the same 303 certificates as `GridCheck.py`.

## A single necessary condition for each missing pair label

Fix one passing prefix. For each frequency z, project the remaining joint row domain onto the single entry of label $2^i+2^j$. Write $W(z)$ for the Walsh transform of a hypothetical layer at this label. Its value must belong to this projected domain. Independent choices of these values can only enlarge the possibilities.

1. For the 16 frequencies with block i zero, try all choices from these domains. A character on this plane depends only on the two retained blocks. Walsh inversion gives the unique projected multiplicities by dividing each signed sum by 16. Discard any noninteger or negative cell. Repeat for the plane with block j zero.
2. Pair the two resulting projection tables along the shared block k. A necessary condition is equality of their k-marginals. For each value of k, label every occurrence on both sides and try every bijection. Each matching specifies a multiset of full six-bit points. Every genuine layer occurs since each of its points supplies such a pairing, even with repeated projections. The search permits repeated points.
3. Compute all 64 coefficients of each matching and test membership in the single-entry domains. If no matching works for this label, the entire prefix is impossible. One failed label is enough. The choice can vary with the prefix.

`OneLayer.py` runs this test on all **951** passing prefixes, without the last quotient. In each case some pair label fails. In the first profile 718 are rejected before matching, 36 need four matchings and two need six. In the second, the corresponding counts are 171 with zero, 22 with 24 and two with 36. For the 303 representatives alone, the histogram is 277, 9, 1, 14, 2 at costs 0, 4, 6, 24, 36. Cost denotes the least number of labelled matchings checked by a failing label, including repeated outcomes when copies coincide.

Run `python3 -B GridJoin.py` and `python3 -B OneLayer.py` from the directory containing the scripts. Neither Python test is used by Lean. The list of length 136, coverage by per-cell lifts, the shared marginal equality, singleton XORs, two balance equations, and the elementary coordinate changes have Lean proofs. Enumerating every remaining anchor, assembling the joins, and verifying the numerical exclusions still require a proof inside Lean. The independent cubic classification and the reduction for arbitrary columns remain separate obligations.

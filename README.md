# Four-point transversals of binary codes of length 32

Can two binary codes have the same weight distribution and the same number of four-point transversals, yet remain inequivalent under every coordinate permutation? For projective codes of length 32, dimension 10 and minimum distance 12, the answer is yes.

A transversal here is a four-element set of coordinates meeting the support of **every** word of weight 20. Write $T(C)$ for the number of such sets in $C$. In both examples $T(C)=10085$, and the numbers of words at each weight agree.

| Weight | 0 | 12 | 13 | 16 | 17 | 20 | 21 | Other |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Words in each code | 1 | 150 | 160 | 271 | 256 | 90 | 96 | 0 |

## Where the distinction matters

An extension here keeps all 32 positions and includes the given code in an 11-dimensional binary linear code of minimum distance at least 12. In the [earlier classification](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/LayersChallenge.lean#L179-L275), $T$ distinguishes the nine permutation classes of extendible codes of dimension 10 and minimum distance at least 12. A separate criterion applies when all nonzero weights lie in $\{12,16,20\}$. The two examples here satisfy neither hypothesis. Even the full weight distribution together with $T$ fails to distinguish them.

The [three statements](results/edge32/Challenge.lean) overlap. The first two use the same pair of examples.

* **`collision`** gives two inequivalent codes with the data above. Their columns are nonzero and pairwise distinct. In both codes the all-one vector has distance 11 and attains the covering radius.
* **`sharp`** gives an upper bound of 11 on the covering radius of every binary linear code of length 32, dimension 10 and minimum distance at least 12 that admits no extension. The examples attain the bound. The universal bound requires neither projectivity nor a particular weight distribution.
* **`maximal_of_spectrum`** applies to every binary linear code of length 32, dimension 10 and minimum distance at least 12 with the displayed distribution. No strictly larger binary linear code on those coordinates can retain minimum distance at least 12.

## How to distinguish the pair

In each example, the bit at position zero records the parity of the word. Pairwise distinct columns make this position unique. Any equivalence must therefore carry one such position to the other. Setting that bit to zero in every word keeps the length fixed and commutes with a permutation fixing the position. The resulting codes have different transversal counts, 930 and 1085. The [separation proof](results/edge32/Edge32Base.lean#L64-L97) uses this difference to rule out equivalence.

Why does extension fail? Every possible 11-dimensional parent has restricted weights by [`Parent32.forced`](results/edge32/All32.lean#L31). Weight 13 is excluded, whereas each example has 160 words of that weight. A word outside the given code in any larger linear code of minimum distance at least 12 would already generate a one-dimensional extension. This proves maximality for the whole displayed spectrum.

The [covering argument](results/edge32/Deep32.lean#L16-L57) first proves that the radius is at most 12. A word at distance greater than 12 would generate an extension whose minimum words all lie in the old code, contradicting the fact that those words span the parent. Distance 12 occurs exactly when an extension exists. This gives 11 as an upper bound without extension. In each example, a maximum weight of 21 puts the all-one vector at distance $32-21=11$, proving sharpness. The [project note](results/edge32/README.md) gives the two matrices. For each example Lean checks two tables of 32 row combinations whose pairwise sums yield all 1024 words. For every coordinate a bit mask marks the weight-20 words that vanish there. Four positions form a transversal exactly when the four masks have empty intersection. The [counting proof](results/edge32/Hit32Mask.lean) connects this test to the definition of a transversal.

## Prior work and credit

The [source edition](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a340bb7ea56a7423bc1a741a8539c5ee3aa9a7ac) and this submission contain the same proofs. The project includes 94 modules from the [covering library](https://github.com/Ranbaixin/three-weight-code-involutions/tree/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32) and seven further Edge32 modules. The library's [prior-work notes](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/README.md#prior-work-and-scope) credit earlier results on the parents, covering radii and support designs.

The [missing-position classification](https://github.com/Ranbaixin/three-weight-code-involutions/blob/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32/README.md#L55-L123) already distinguishes these two codes and gives their weight distribution. Its [covering analysis](https://github.com/Ranbaixin/three-weight-code-involutions/blob/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32/README.md#L188-L200) gives radius 11. The [reconstruction proof](https://github.com/Ranbaixin/three-weight-code-involutions/blob/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32/Rebuild32Across.lean#L84-L89) identifies their even subcodes by a permutation. This already explains why $T$ agrees, since every word of weight 20 is even. Here the two counts of 10085 are certified directly. Clearing the parity bit changes every word of weight 21 to a word of weight 20. With these words included, the counts differ.

The [incidence check](https://github.com/Ranbaixin/three-weight-code-involutions/blob/fa92670dc3da26343989ac849e58abba7549b277/rebuild32/incidence.py) counts 10050 four-sets contained in exactly two supports of weight 12. That is a different statistic. We claim no priority for the examples. Novelty is unknown.

Ranbaixin maintains the project under the [MIT license](LICENSE). Lean, Mathlib and the external checkers retain their own licenses. OpenAI Codex developed the Lean proofs, certificates, checks and exposition. Earlier shared work used DeepSeek and MiMo. The [formalization record](results/edge32/formalization.yaml) gives the sources and the roles of those tools. Separate Codex sessions reviewed the work. No human mathematical or peer review is claimed.

## Checking the statements

The [solution](results/edge32/Solution.lean) proves all three targets. The [Palomar configuration](results/edge32/palomar.json) leaves the choice of external checkers to Palomar. The [local configuration](results/edge32/comparator.json) names the checkers used by `compare.sh full`. Both select the same declarations and permit the same three axioms. The original [file manifest](results/edge32/SHA256SUMS) covers the source edition. The citation, formalization record and Palomar configuration are additional files. Run the [local checks](results/edge32/README.md#reproduction) from `results/edge32`. In this nested layout, choose a fresh output path outside the checkout for `compare.sh`.

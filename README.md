# Four-point transversals of binary codes of length 32

These two binary [32,10,12] codes cannot be distinguished by their full weight distributions and a four-position count together. Both attain covering radius 11 among codes that admit no extension to dimension 11 at the same length and distance. The extension hypothesis in the earlier classification by transversal counts is essential.

## What is compared

A code is a binary linear subspace on 32 labelled coordinates. Equivalence permits every permutation of those coordinates. For a code $C$, let $T(C)$ count the four-element subsets of coordinates meeting the support of **every** word of weight 20 in $C$. Each subset counts once.

[Challenge.lean](Challenge.lean) states three targets in `ThreeWeight.Edge32Comparison`. [Solution.lean](Solution.lean) applies the corresponding existing declarations in `ThreeWeight.General.Edge32`. Each row below names a comparison target. The conclusions overlap.

| Target | Original source | Scope |
| --- | --- | --- |
| `collision` | `Edge32.lean`, line 44 | There exist two inequivalent projective binary [32,10,12] codes with the weight frequencies below and $T=10085$ for both. Neither embeds in a binary linear [32,11] supercode of minimum distance at least 12 on the same coordinates. Both have covering radius 11. The all-one word attains distance 11 in each. |
| `sharp` | `Edge32.lean`, line 54 | Every binary linear [32,10] code of minimum distance at least 12 with no such embedding has covering radius at most 11. Two inequivalent examples attain it. Only the examples are required to be projective. |
| `maximal_of_spectrum` | `Edge32.lean`, line 27 | For any binary linear [32,10] code of minimum distance at least 12 with the displayed full spectrum, every same-length linear supercode of minimum distance at least 12 is the code itself. |

| Weight | 0 | 12 | 13 | 16 | 17 | 20 | 21 | All other weights |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Frequency | 1 | 150 | 160 | 271 | 256 | 90 | 96 | 0 |

Projectivity in the statement requires each coordinate to be nonzero on some word and each pair of coordinates to differ on some word. The concrete `maximal` and the auxiliary `radius_twelve_iff` stay in the original modules. [Audit.lean.txt](Audit.lean.txt) requests their axiom lists. They are outside the three comparison targets.

## Relationship to existing proofs

The [fixed covering and extension library](https://github.com/Ranbaixin/three-weight-code-involutions/tree/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32) supplies all 94 local dependencies. Its [comparison statements](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/LayersChallenge.lean#L179-L275) include separate classification results restricted to three-weight codes or codes admitting an extension. These witnesses fall outside both hypotheses. The earlier `boundary` example uses two different values of $T$, 160 and 272, and only one member admits an extension.

The two matrices also occur as mark 2, with replacement column $(0,1)$ for exponents 3 and 5, in the [missing-position family](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32) and [reconstruction project](https://github.com/Ranbaixin/three-weight-code-involutions/tree/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32). Their [finite check](https://github.com/Ranbaixin/three-weight-code-involutions/blob/fa92670dc3da26343989ac849e58abba7549b277/rebuild32/incidence.py) counts 10050 four-subsets contained in exactly two minimum supports. That statistic uses weight 12. This comparison uses the [weight-20 transversal definition](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/Hit32Defs.lean#L16-L20). We make no claim of new examples, priority or peer review.

## Why the examples are different

Identify the positions with the elements of $\mathbb F_{32}$ using the polynomial $X^5+X^2+1$. Use the two lists of columns $(x,x^e)$ with $e=3,5$. In each list replace the zero column by $(0,1)$. The rows below are hexadecimal bit masks. The least significant bit is position zero.

```text
Y3  aaaaaaaa cccccccc f0f0f0f0 ff00ff00 ffff0000 fcc0566b 2d872d78 b24de8e8 9699333c caf6a360
Y5  aaaaaaaa cccccccc f0f0f0f0 ff00ff00 ffff0000 6c6cc937 4bee2d88 a50f99cc f5c963a0 8474b7b8
```

Position zero records the parity of every word. This property singles it out because no two columns coincide. An equivalence between the two codes must therefore preserve that position. Setting it back to zero commutes with such a permutation. But the two codes before replacement have different transversal counts, 930 and 1085. This rules out equivalence.

The weight 13 in the displayed spectrum prevents containment in an optimal length-32 code of dimension 11. A strictly larger code with minimum distance at least 12 would already give an extension by one dimension. The covering bound follows because a word at distance at least 12 also gives such an extension. In each example, the largest weight is 21, so the all-one word has distance exactly 11.

## Reproduction

Use Lean 4.35.0, Python 3.11 or later, Bash and GNU coreutils. Start in a fresh checkout. The first Lake command fetches dependencies. The proof check uses the files pinned in [lake-manifest.json](lake-manifest.json).

```bash
sha256sum --check --strict SHA256SUMS
lake exe cache get
python3 -IB tables.py
bash compare.sh core ../check-core .lake/packages
```

The output directory must be new and outside this tree. The core check compiles 102 proof modules with warnings as errors, replays them with leanchecker and audits 36 declarations. It also checks rejected assignments to False and compiles five variants of the independent specification. The intentional holes occur only in the comparison statements. The harness materializes the negative [test](Wrong.lean.txt) and [axiom queries](Audit.lean.txt) only in the output directory. The command-line package Cli needs no separate build for these import closures. To build only the proof library, use `lake build Solution`.

For the extended comparison, put compatible versions of `leanexport`, `con-ron` and `nanoda_bin` on PATH. Use the full check in place of the core command.

```bash
bash compare.sh full ../check-full .lake/packages
```

The full check also exports the solution and each exercise separately. It uses Lean's Comparator, con-ron with verification enabled and NanoDa. The unmodified specification must pass. Mutations to the count, radius bound, dimension or weight defining the transversal test must fail at the expected declaration.

The [table check](tables.py) adapts the original certificate generator for a read-only comparison. It recomputes the columns, all 1024 words for each example and the four-position counts. It checks the generated source against the four existing table files without replacing them. Lean verifies the finite tables in the kernel. Python is not a proof assumption.

## Provenance

The [upstream record](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/formalization.yaml) identifies Ranbaixin as the project author and responsible maintainer. It credits OpenAI Codex and GPT-6 family models with proof development and checking. DeepSeek Flash contributed an earlier argument involving an index exchange. MiMo V2.6 Flash and Pro assisted earlier project checks.

Ranbaixin maintains this [MIT-licensed](LICENSE) supplement. OpenAI Codex developed the additional Edge32 proofs, certificate generator and checks. Separate Codex sessions reviewed the mathematics, computed the examples independently and checked the source mapping. [inputs.json](inputs.json) pins the 94 upstream proof modules and seven additional modules. The comparison interfaces and reproduction scripts are included in [SHA256SUMS](SHA256SUMS). No external classification or model judgment serves as an axiom.

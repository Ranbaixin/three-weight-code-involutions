# A sharp dimension bound for binary three-weight codes of length 48

## Research branch

[Sharp dimensions and motion](RESEARCH.md) adds the general fixed-code inequalities and two independent comparison configurations. The original submission metadata below continues to describe the earlier version.

**The maximum dimension is 8** if every nonzero word has weight 20, 24 or 28 and some coordinate automorphism has a common cycle length greater than one on all 48 coordinates. The upper bound allows zero and repeated columns. An explicit projective code attains it, realizes all three weights and admits sixteen 3-cycles.

A second sharp result concerns doubly even self-complementary binary codes of length 48, minimum distance at least 20, admitting sixteen 3-cycles. **Their maximum dimension is 9.**

[Mathematical proof](PROOF.md) · [Literature and novelty assessment](LITERATURE.md) · [Independent finite checks](SEARCH.md) · [Original involution release](https://github.com/Ranbaixin/three-weight-code-involutions/releases/tag/v1.0.0)

## Scope and proof

An automorphism of a nine-dimensional code with these allowed weights can have no nontrivial common cycle length. In particular the code cannot admit a nontrivial semiregular permutation group on the coordinates, since the cycles of any nonidentity element of such a group all have length equal to its order. The general existence question in [Table 1 of Kiermaier et al.](https://doi.org/10.1007/s10623-022-01118-z) allows codes with no such symmetry and remains outside this theorem.

The third moment excludes larger dimensions and a parity argument handles even cycles. This leaves the cycle type $3^{16}$. Its two possible fixed subcodes are excluded using the second moment, quadratic signs and a gap in the number of positive values of an invariant cubic sign. The Lean upper bound uses no external search results.

| Lean declaration in `ThreeWeight` | What it proves |
|---|---|
| [maximum_dimension_eight](Maximum.lean) | Full support, including attainment |
| [maximum_including_zero_columns](Maximum.lean) | The same maximum allowing zero columns |
| [projective_maximum_dimension_eight](Projective.lean) | The same maximum with distinct nonzero columns and all three weights present |
| [three_cycles_excluded](ExcludeTwo.lean) | Exclusion of cycle type $3^{16}$ in dimension nine |
| [self_complementary_maximum_nine](SelfComplementary.lean) | The second sharp dimension bound |

See [CodeSpec.lean](CodeSpec.lean) and [Cycles.lean](Cycles.lean) for the definitions. The code is a submodule of the 48-coordinate binary word space. Dimension is Mathlib's finrank and the common cycle length uses the minimal period of each position. The [generator](Witness.lean) and [projectivity check](Projective.lean) use kernel computation.

## Reproduce

Use the pinned Lean 4.35.0 toolchain and Mathlib revision from the manifest. With the repository checked out at this revision, run

```sh
lake exe cache get
lake build Projective SelfComplementary
```

To additionally replay every local module used by the sharp theorems, check their axiom reports and reproduce the literature comparisons and both finite searches, use Bash, Python 3.10+ and a C++20 compiler.

```sh
./replay.sh
```

The script checks for exactly `propext`, `Classical.choice` and `Quot.sound` on the audited declarations. Running `python3 -B compare.py` separately reproduces the comparisons with the published appendix example and an ordinary optimal quasi-cyclic code. The searches and comparisons have no role in Lean elaboration.

## Version history

This research branch extends [v1.0.0](https://github.com/Ranbaixin/three-weight-code-involutions/tree/v1.0.0). The [earlier proof](Solution.lean), [challenge](Challenge.lean), comparator configuration, registry metadata and manual preflight workflow describe that original involution result only. The challenge has three deliberate comparison placeholders. It is outside the import graph of the proofs here. The branch has no registry endorsement.

Ranbaixin maintains the project. OpenAI Codex developed the proofs, searches and reproducibility checks under the maintainer’s direction. The repository uses the MIT license.

# The projective dimension bound at length 48

## Conditional Lean reduction for the column step

[Joint Walsh refutations](JOINT.md) use a single system of congruences for the four missing layers. The Lean proof in [PrefixRows](PrefixRows.lean) produces the anchored prefix from a hypothetical lift. [JointRows](JointRows.lean) proves the soundness of the row test and splitting rules. Both finite prefix checks remain to be proved in Lean. [SixLayer](SixLayer.lean) proves a separate two-trial reconstruction lemma with full label rank.

Run `lake build JointSolution` with the pinned dependencies. The separate `JointChallenge` is for statement comparison only. For the full external calculation use `c++ -std=c++20 -O3 unrestricted/joint_rows.cpp -o joint_rows && ./joint_rows`. No output of that program is an assumption of a Lean theorem. The independent coverage of the cubic signs is also open in Lean.

[Projection tables](GRIDS.md) reduce the set of tables to a list of length 136. [The fifth-layer check](PAIRING.md) gives an alternative to the joint certificates. Run `lake build GridSolution` to check the new local lemmas. The separate `GridChallenge` is for comparison only. It shares the proof-free table definitions in `GridSpec`. With a two-point zero layer, `Anchor.four_anchors` reduces the nonzero point to 3, 6, 23 or 63 by minimizing the sum of low indices. Run the Python checks from `unrestricted/` with Python 3.11 or newer, without optimization. Neither conditional chain is a complete Lean resolution of the unrestricted maximum.

## Research extension

[The all-columns argument](ALL-COLUMNS.md) removes projectivity using a two-block projection. [The independent reduction](REPETITIONS.md) avoids orbit data for the repeated-column step. The final projective exclusion still uses external computations. The new [Lean lemma](Projection.lean) covers the additive table contradiction. Run `lake build +Projection` to check it. Earlier descriptions of scope below refer to the projective proof alone.

**No projective binary [48,9] code has all nonzero weights in {20,24,28}.** The computer-assisted proof allows any automorphism group, including the trivial group. Together with the explicit eight-dimensional example and the third-moment bound, it gives maximum dimension **8**. The example realizes all three weights.

[Proof and finite algorithms](UNRESTRICTED.md) · [Lean interface](Certificate.lean) · [Reproduction script](unrestricted/replay.sh) · [Expected counts](unrestricted/expected.txt) · [Literature assessment](LITERATURE.md)

The proof filters cubic signs down to eight affine families and one linear normal form. Two different column searches exclude that form. The result addresses the length-48, dimension-nine row with multiplicities $(171,163,177)$ in [Table 1 of Kiermaier et al.](https://epub.uni-bayreuth.de/id/eprint/7176/1/s10623-022-01118-z.pdf#page=10).

**Formal status.** The unrestricted exclusion is a computer-assisted proof with partial Lean verification. Two explicit hypotheses in [Certificate.lean](Certificate.lean) remain external. `Coverage` concerns the eight affine families and `NoColumns` concerns the final column problem. The Lean kernel verifies the equivalence with the original code problem, correlation and layer constraints, Walsh obstructions for the seven discarded inputs, centering of the remaining one and the implications of both hypotheses. Neither external computation is imported as an axiom.

With the pinned Lean 4.35.0 toolchain, Bash, Python 3.10+ and a C++20 compiler, run

```sh
lake exe cache get
./unrestricted/replay.sh
```

Use `./unrestricted/replay.sh --finite` for only the integer computations, or `./unrestricted/replay.sh --lean` for only the build, kernel replay and axiom audit. The [full log](unrestricted/verified.txt) records the successful run. This research branch has no journal or registry endorsement.

## Earlier unconditional Lean results with symmetry

**The maximum dimension is 8** if every nonzero word has weight 20, 24 or 28 and some coordinate automorphism has a common cycle length greater than one on all 48 coordinates. The upper bound allows zero and repeated columns. An explicit projective code attains it, realizes all three weights and admits sixteen 3-cycles.

A second sharp result concerns doubly even self-complementary binary codes of length 48, minimum distance at least 20, admitting sixteen 3-cycles. **Their maximum dimension is 9.**

[Mathematical proof](PROOF.md) · [Literature and novelty assessment](LITERATURE.md) · [Independent finite checks](SEARCH.md) · [Original involution release](https://github.com/Ranbaixin/three-weight-code-involutions/releases/tag/v1.0.0)

### Scope and proof of the symmetry results

An automorphism of a nine-dimensional code with these allowed weights can have no nontrivial common cycle length. In particular the code cannot admit a nontrivial semiregular permutation group on the coordinates, since the cycles of any nonidentity element of such a group all have length equal to its order. For projective codes the separate argument above also handles every remaining cycle type.

The third moment excludes larger dimensions and a parity argument handles even cycles. This leaves the cycle type $3^{16}$. Its two possible fixed subcodes are excluded using the second moment, quadratic signs and a gap in the number of positive values of an invariant cubic sign. The Lean upper bound uses no external search results.

| Lean declaration in `ThreeWeight` | What it proves |
|---|---|
| [maximum_dimension_eight](Maximum.lean) | Full support, including attainment |
| [maximum_including_zero_columns](Maximum.lean) | The same maximum allowing zero columns |
| [projective_maximum_dimension_eight](Projective.lean) | The same maximum with distinct nonzero columns and all three weights present |
| [three_cycles_excluded](ExcludeTwo.lean) | Exclusion of cycle type $3^{16}$ in dimension nine |
| [self_complementary_maximum_nine](SelfComplementary.lean) | The second sharp dimension bound |

See [CodeSpec.lean](CodeSpec.lean) and [Cycles.lean](Cycles.lean) for the definitions. The code is a submodule of the 48-coordinate binary word space. Dimension is Mathlib's finrank and the common cycle length uses the minimal period of each position. The [generator](Witness.lean) and [projectivity check](Projective.lean) use kernel computation.

### Reproduce the earlier symmetry results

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

# Literature comparison and scope

**Review date 2026-12-20 UTC.** I found no matching proof of the unrestricted projective exclusion or of the sharp common-cycle bound in the public articles, preprints and tables checked below. This is a targeted literature search. It cannot establish priority or rule out unpublished computations. Search terms included the weight triples and their multiplicities, projective three-weight codes, triple sum sets, binary cubic codes, fixed-point-free automorphisms of order three, quasi-cyclic codes and doubly even self-complementary $[48,10,20]$ codes. Both the web and the arXiv literature index were searched.

## Unrestricted projective result

The [new argument](UNRESTRICTED.md) rules out exactly the dimension-nine projective row with weights 20, 24 and 28. Follow-up searches used the multiplicity triple, the three weights, the self-complementary parameters and the strongly walk regular graph terminology. This gives a concrete question from the literature for a coding-theory paper. The eight-dimensional lower bound, the number of cubic orbits and the Reed–Muller enumerator are prior results. The proposed contribution is the link from column-pair multiplicities to a single possible sign and its exclusion by two finite column searches.

[Brier and Langevin](https://doi.org/10.1109/ITW.2003.1216724) classified the cubic parts in nine variables. Their [weight enumerator](https://langevin.univ-tln.fr/project/cubics/rm-3-9.txt) provides an external cross-check on the eight families. The full orbit and coefficient enumeration in this repository works independently of the published count.

There is an equivalent question for projective doubly even self-complementary binary $[48,10]$ codes of minimum distance at least 20. Adjoining the all-one word to a putative nine-dimensional code gives such a code. Conversely choose a linear functional on a putative ten-dimensional code that takes value one on the all-one word and differs from each of the 48 coordinate forms. There are 512 choices before excluding those forms. Its kernel has dimension nine and no identically zero coordinate. Two coordinate forms cannot coincide on the kernel, since their nonzero difference vanishes on the all-one word and therefore cannot be the chosen functional. Complementing words bounds the nonzero kernel weights by 28. The kernel is the required projective code.

For publication, the main remaining risks are prior work under different terminology and the coverage of the finite checks. Independent expert review of the transformations and a fresh reproduction are appropriate before a priority claim. A formalization paper about the unrestricted result would still need to discharge both explicit hypotheses in [Certificate.lean](Certificate.lean). No journal submission, new public registration or external review has been made for this result.

## What is already known

* [Kiermaier, Kurz, Solé, Stoll and Wassermann, *On strongly walk regular graphs, triple sum sets and their codes*](https://doi.org/10.1007/s10623-022-01118-z) develop the moment identities in §2.2. Their [Table 1, pp. 653–654](https://epub.uni-bayreuth.de/id/eprint/7176/1/s10623-022-01118-z.pdf#page=9) gives at least 86 projective types at length 48, dimension 8, weights 20, 24 and 28. It lists the dimension-nine case with multiplicities $(171,163,177)$ as open. Section 3.1 discusses prescribing automorphism groups in constructions. The earlier symmetry theorem eliminates common cycle lengths at dimension nine. The new projective calculation covers mixed cycles and trivial groups as well.
* The fixed-space decomposition for prime-order permutations is classical. See [Huffman (1986)](https://doi.org/10.1109/TIT.1986.1057233) and [Altunbulak et al., *On the permutation automorphisms of binary cubic codes*, §2](https://arxiv.org/pdf/2402.10667#page=2). The latter studies groups of codes admitting a fixed-point-free permutation of order three. Our exclusion only needs that one element, regardless of the rest of the group. The description of weight divided by four and its polarizations also occurs in the [code-loop literature](https://www.cs.du.edu/~petr/data/talks/code_loops_of_both_parities.pdf#page=6).
* [Freibert and Kim, Lemmas 5.9–5.11](https://arxiv.org/pdf/1203.1527#page=15) derive the distribution $(1,348,326,348,1)$ at weights $(0,20,24,28,48)$ for a hypothetical self-complementary $[48,10,20]$ subcode of the extended quadratic residue code. Our second theorem applies to any doubly even self-complementary code of this length and minimum distance at least 20 **if** it admits a permutation of cycle type $3^{16}$. It rules out that symmetry even without requiring an embedding in the quadratic residue code.
* Grassl's ordinary binary minimum-distance tables give 20 at both [dimension 9](https://www.codetables.de/BKLC/BKLC.php?q=2&n=48&k=9) and [dimension 10](https://www.codetables.de/BKLC/BKLC.php?q=2&n=48&k=10). Those bounds do not prescribe the full weight set. They are unchanged by the present results.

## Direct comparisons

Run `python3 -B compare.py`. These checks are separate from the Lean theorems.

The [Appendix A generator](https://epub.uni-bayreuth.de/id/eprint/7176/1/s10623-022-01118-z.pdf#page=26) and our witness have the same weight enumerator. For each coordinate count the number of unordered weight-three dual supports containing it. In generator coordinates this counts unordered triples of distinct columns with sum zero. A coordinate permutation preserves the histogram.

| Number of triples through the coordinate | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|
| Appendix A, dimension 8 | 1 | 10 | 12 | 20 | 5 |
| [Witness.lean](Witness.lean) | 3 | 3 | 21 | 15 | 6 |

The codes are inequivalent. In fact the singleton class forces every automorphism of that appendix example to fix a coordinate. The comparison covers just one published matrix. We make no increase to the lower bound of 86 types.

For the Gulliver–Bhargava quasi-cyclic construction in the [dimension-ten table](https://www.codetables.de/BKLC/BKLC.php?q=2&n=48&k=10), the reconstructed distribution is $(1,330,388,276,27,2)$ at weights $(0,20,24,28,32,36)$. The code lacks the all-one word. In the block convention of [compare.py](compare.py), the hexadecimal words `3edf0f7bc7ad`, `d3eff0c7bd7a` and their XOR all have weight 32. Their span has dimension two and intersects every nine-dimensional subcode nontrivially. This particular parent code cannot supply even an asymmetric nine-dimensional example.

## Assessment of the earlier symmetry result alone

Within that earlier result, the strongest case for publication is the order-three obstruction and its proof by sign correlations. The gap lemma in [Correlation.lean](Correlation.lean) applies to invariant cubic signs on a binary space of size 256 independently of any generator matrix. The two sharp bounds, the zero-column correction, and the explicit distinction from the appendix example make a short coding-theory note plausible. A formalization audience could also evaluate the proof's use of abstract submodules and an upper bound independent of the finite searches.

The main limitation is the fixed length and symmetry assumption. The symmetry theorem alone leaves the unrestricted table entry open. Before making a priority claim, check any available complete lists of eight-dimensional representatives and related classifications of self-complementary codes. A general gap theorem for other dimensions or constraints on mixed cycles would broaden the mathematical contribution. There has been no submission or editorial assessment of this branch.

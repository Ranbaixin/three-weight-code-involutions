# Four affine classes at weight 164 in RM(3,9)

Research note and Lean verification guide.

## The statement

Let $g$ be a sign on the nine-dimensional binary vector space. Suppose its sum is $-184$ and each multiplicative first difference $g(x)g(x+u)$ is quadratic. Then up to invertible affine changes **of the input** there are exactly four possibilities. No individual Fourier coefficient, value at the origin, or lift to a linear code is prescribed.

Equivalently, consider binary polynomials of degree at most three, with their square-free representatives, as truth tables. Their supports of size 164 fall into four affine classes. For this convention the support is the positive set of $g$, of size $(512-184)/2$. Writing $g=(-1)^f$, its indicator is $1+f$ in the binary field. Indeed, taking coordinate differences removes the variable from monomials containing it and kills the other monomials. The degree condition is equivalent to vanishing fourth differences. This explains the relation between the sign formulation used in Lean and the Reed–Muller convention.

The theorem [`ThreeWeight.Unrestricted.Four.exact_classification`](ExactFour.lean) gives four admissible representatives, existence and uniqueness of the representative index. The affine map carrying one presentation to another need not be unique. The indices 0, 1, 4, 5 refer to the masks in [NormalForm.lean](NormalForm.lean), with bit 0 denoting coordinate 0. [FullCoverage.lean](FullCoverage.lean) also discharges the earlier eight-representative question `Coverage`. The sharp [length-48 result](LEAN48.md) has its own proof using the additional spectrum constraints available for codes.

## Argument

Write $R(u)=\sum_x g(x)g(x+u)$. The first part of [the dimension-bound argument](LEAN48.md) gives a nonzero direction $u$ with $R(u)=256$. [SliceRank.lean](SliceRank.lean) uses just the sign, cubic and total-sum hypotheses. The derivative is negative on one coset of a seven-space and constant on each of its four cosets. Put the exceptional coset at tag zero and write the variables as six coordinates $z$, a two-bit tag $t$ and a last bit $s$ along $u$.

On each nonzero tag the sign is independent of $s$. The three signed sums on the common six-dimensional section add to $-92$. The three restrictions differ by quadratic twists. The congruence and bias estimates in [TwistTriple.lean](TwistTriple.lean) and [TwistFrame.lean](TwistFrame.lean) leave $(-36,-28,-28)$ or $(-36,-36,-20)$ up to permutation.

Normalize a slice of sum $-36$ to $F(x,y)=-P(x)P(y)$, with $P(x)=2[x=0]-1$ on a binary three-space. The pure quadratic terms in each twist can be killed uniquely by translations within the two axes. The three origins extend to one affine choice over the tag plane. The product of the four slices at $s=0$ is an affine sign by the second difference in the tag variables. A shear of the last bit removes it. The exceptional restriction is now $(-1)^s$ times the product of the other three. See [Shear.lean](Shear.lean), [MixedShift.lean](MixedShift.lean) and [GlueChart.lean](GlueChart.lean).

Each positive-tag restriction is of the form
$$\epsilon P(x)P(y)(-1)^{x^TMy+a^Tx+b^Ty}.$$
Expanding $P(x)P(y)$, the sum without $\epsilon$ is
$$4-16([a=0]+[b=0])+8\sum_{My=a}(-1)^{b^Ty}.$$
The last term is zero unless both image conditions hold, in which case the fibre size is $2^{3-\mathrm{rank}(M)}$ and the sign is constant on the fibre. [FiveTypes.lean](FiveTypes.lean) and [SixForms.lean](SixForms.lean) implement the resulting small classification.

* For two twists of sum $-28$ each has a rank-one matrix $ab^T$ and both offsets nonzero. In each axis the two covectors are equal or independent. Interchanging axes gives three cases.
* With two anchors, the remaining twist of sum $-20$ has rank one, two or three. At rank two the reduced nonzero offsets pair to zero. A joint choice of bases handles these offsets while preserving the anchor.

The six explicit affine identifications in [SixMaps.lean](SixMaps.lean) land on indices 1, 5, 0, 1, 5, 4 in that order. Every linear part is proved invertible and every identity is checked in the kernel on all 512 inputs. The inverse map gives the orientation required in the statement.

## Separation and the finite calculations

Let $N(g)$ count the linear forms $\ell$ with $|\sum_x g(x)(-1)^{\ell(x)}|=8$. A translation changes only the signs of coefficients. Linear substitution permutes the dual space. Hence [this count](Invariant.lean) is affine invariant.

|Index|0|1|4|5|
|---|---:|---:|---:|---:|
|$N(g)$|303|343|301|323|

For each representative, the files `Good*.lean` verify a polynomial witness of degree at most three. The files `Count*.lean` check all signs and the total sum. A bit vector stores negative entries in the order of `readCube`, which reverses the nine bits compared with the mask convention. Each of the 512 low-stage Walsh coefficients per representative is checked before it is reused. [WalshBlocks.lean](WalshBlocks.lean) and [WalshProof.lean](WalshProof.lean) connect these integers to the full character sums. None of the search code is an assumption of the theorem.

The [Brier–Langevin data](https://langevin.univ-tln.fr/project/cubics/) include the classification of cubic forms and a [weight enumerator](https://langevin.univ-tln.fr/project/cubics/rm-3-9.txt). The enumerator gives a count of words at this weight. Equivalence of the complete functions requires keeping track of lower-degree terms. No external classification is imported into the proof. We make no priority claim.

## Reproduction

Use a fresh checkout, the supplied Lean 4.35.0 toolchain and locked Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Python 3 and the standard build dependencies are required. All source files are here. The source field of `exact48.json` identifies the original proof baseline and is not needed for checkout.

```sh
python3 -IB replay164.py --sources-only
lake exe cache get
lake env python3 -IB replay164.py
```

With `leanexport`, `con-ron` and `nanoda_bin` on the executable path, use `lake env python3 -IB replay164.py --compare` for the full run. The script writes to a fresh subdirectory under `.lake`. It checks 94 input digests, compiles 85 implementation modules with warnings treated as errors, replays them, audits 118 named declarations and tests five incorrect statements. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The comparison selects four statements in [exact-comparator.json](exact-comparator.json). Only the challenge uses placeholders. Its definition of the four indices is kept in [a separate module](ExactIndices.lean) to reproduce the names of the numeral positivity proofs without introducing a dependency on the implementation. The proof imports only verified source modules.

Neither the default Lake targets nor the older comparison configuration checks these four roots. No submission or registration is implied.

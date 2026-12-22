# A kernel-checked sharp dimension bound at length 48

Research draft for the revision of [the computational preprint](preprint/codes48-v1.pdf).

## Statement

Let $C\leq\mathbf F_2^{48}$. Suppose every nonzero word has weight in $\{20,24,28\}$. Then $\dim C\leq 8$, and equality is attained with all three weights. There is no assumption of symmetry, projectivity or effective length. In particular, zeros and repetitions are permitted among the coordinate functionals.

The theorem is `ThreeWeight.maximum_arbitrary_columns` in [Arbitrary.lean](Arbitrary.lean). The hypothesis requiring all three weights to occur is treated separately by `ThreeWeight.maximum_arbitrary_three`. Both statements use `IsGreatest`. The [example](Witness.lean) has enumerator $1+75z^{20}+99z^{24}+81z^{28}$. An additional consequence by adjoining the all-one word is that doubly even self-complementary binary linear codes of length 48 with minimum distance at least 20 have dimension at most 9, sharply. For the reverse implication take a coordinate-zero section. Every nonzero word of the section has weight at most 28 since its complement belongs to the original code and is nonzero. This last consequence is a mathematical corollary here. The machine-checked roots packaged below concern the three-weight bound.

## Proof and verification boundary

The [original table of parameters](https://epub.uni-bayreuth.de/id/eprint/7176/1/s10623-022-01118-z.pdf#page=10) lists the projective dimension-nine case with multiplicities 171, 163 and 177 as open. The present revision supplies a proof of the bound stated in v1 that can be replayed entirely in Lean. Two tasks previously handled by external computations admit the following replacements.

### Obtaining a marked derivative

The corrected moment identity in [Reduction.lean](Reduction.lean) bounds the dimension by nine even when columns vanish. Suppose equality holds and label messages by $V=\mathbf F_2^9$. For the list of coordinate functionals $c_i$ put $A(x)=\sum_i(-1)^{c_i(x)}$. There is a sign $g$, with quadratic first differences, such that
$$A(x)^2=32-32g(x)+2304[x=0].$$
Indeed the phase away from zero is $(-1)^{\mathrm{wt}(x)/4}$, where the weight is taken after encoding. Its first differences follow from self-orthogonality and the intersection formula. Let $p(l)$ count unordered pairs of distinct positions whose column sum is $l$. Expanding the square gives $\widehat g(l)=72-32p(l)-256[l=0]$, including the constant-frequency correction ([DoubleRaw.lean](DoubleRaw.lean)). In particular $\sum g=-184-32t$ for $t$ equal pairs.

Write $D_ug(x)=g(x)g(x+u)$ and $R(u)=\sum_xD_ug(x)$. For sum $-184$, [SliceRank.lean](SliceRank.lean) shows that some nonzero direction has $R(u)=256$. Only the sum and cubic-sign conditions are used here. A nonzero period is impossible by the eight-dimensional quotient and divisibility of its correlations. The quadratic bias identity leaves values 128 or 256 above 64. Some nonzero direction exceeds 64 since $\sum R=184^2$. If the maximum were 128, choose such a direction and let $H$ be its derivative radical of order 32. The six negative cosets contribute zero to $\sum g$, leaving ten positive cosets.

For $p\in H\setminus\{0,u\}$ the sums of $D_pg$ on the sixteen cosets have squared norm at most 2048. A positive contribution from a direction outside the span of $p,u$ in the corresponding correlation identity would make $g$ affine on each translate of an eight-point subspace. Summing the correlations on that subspace would give at least $8\cdot184$, exceeding $512+7\cdot128$. The bound follows by retaining only the four remaining directions.

If a derivative sum on one coset exceeds 16 it equals 32, and all the other coset sums for that derivative are zero or have magnitude 32. This follows by translating quadratic signs. A coset sum of $g$ below $-16$ exists. If all were at least $-24$, that coset would contain two positive pairs parallel to $u$. Subtract representatives of the pairs to obtain a free $p$ for which the derivative sum exceeds 16. At most two cosets can then have nonzero derivative sum by the energy bound. On all others the elementary intersection inequality bounds the sum of $g$ below by $-16$, so the ten sums total at least $-176$, a contradiction. A coset below $-24$ forces a derivative sum above 16 for every free $p$. Thus $R(p)\le64$ for each of them. The squared norm of the coset sums of $g$ is at most $512+128+30\cdot64=2560$, in conflict with Cauchy–Schwarz on the ten cosets.

### Excluding equal columns

Translate the column list by a repeated column. This introduces two zeros, preserving $A^2$. For $t\ge1$ a shorter second-moment estimate in [DoubleRank.lean](DoubleRank.lean) again forces a marked derivative. The Walsh congruence pins its negative coset at the origin. The three nonprincipal quotient Walsh coefficients are at most 72 and sum to at least 216. Hence all are 72 and $t=1$. Each positive coset has sign sum $-72$.

For every mark $u$, $A(u)=-8$. Indeed the derivative is negative on its radical, so $g(0)g(u)=-1$. Since $g(0)=1$ and $u\ne0$, the square identity gives $A(u)^2=64$ ([DoubleAmp.lean](DoubleAmp.lean)). In the case $A(u)=8$ the 28 columns vanishing at $u$ give a lower bound $4\cdot128\cdot29=14848$ for the sum of $(A(h)+A(h+u))^2$ on the radical. Only one off-diagonal contribution from two zero columns is needed. The two exceptional points and the other 126 points give only $2\cdot56^2+126\cdot64=14336$.

On a six-dimensional section of a positive coset the sign has sum $-36$. The splitting lemma supplies a subgroup of order eight on whose seven nonzero points the restricted correlation is 32. For each such point $v$, the translated quadratic sums give $R(v)+R(v+u)=384$. One summand corresponds to a mark and the other amplitude vanishes. Summing amplitudes on the resulting subgroup of order sixteen gives $48-8-7\cdot8=-16$. Character orthogonality makes this sum nonnegative. This is the contradiction in [DoubleJoin.lean](DoubleJoin.lean).

### Closing the dimension-nine case

Distinct columns can be translated by a missing functional so that none is zero. The projected sign has sum $-184$. The marked-direction theorem and the extra spectral conditions on actual lifts yield `SpectrumCover` via [ProjectiveClosed.lean](ProjectiveClosed.lean). General affine classification of all cubic signs of this bias is unnecessary.

[Columns.lean](Columns.lean) excludes a lift of the remaining model. Its two zero-layer cases are [OriginTwo](OriginTwo.lean) and [OriginFour](OriginFour.lean). The formal coverage, pruning and terminal checks are imported together. The finite data are inputs to proved tests. The kernel checks the reductions used by `decide +kernel`. No orbit table, process exit code, or external enumerator is a hypothesis of the upper bound.

## Reproduction

The files in this branch contain all required solution modules. The source identifier in `maximum48.json` describes the pre-assembly working version. No checkout of that identifier is needed. The Lean version is 4.35.0 and the Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the locked manifest. Use a fresh checkout with Python 3 and the indicated Lean release.

```sh
python3 -IB replay48.py --sources-only
lake exe cache get
lake env python3 -IB replay48.py
```

The last command builds 111 modules, audits 155 declarations against `propext`, `Classical.choice` and `Quot.sound`, checks eleven ill-typed alternatives and a group of damaged certificates, then replays the modules using `leanchecker`. The expected [transitive axioms](lean48-axioms.json) are listed by declaration. Logs are stored in a fresh directory under `.lake`. Old default Lake targets are insufficient for this result.

For an independent comparison use `lake env python3 -IB replay48.py --compare` in place of the last command, with `leanexport`, `con-ron`, `nanoda_bin` and the Lean comparator available. The 12 comparison roots and external kernel arguments are in [complete-comparator.json](complete-comparator.json). The challenge contains intentionally open signatures. Its module is compiled only after the solution is built, replayed and exported. The actual status of each check belongs to the accompanying verification record.

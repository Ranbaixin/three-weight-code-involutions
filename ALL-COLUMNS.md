# A dimension bound for binary codes with weights 20, 24 and 28

**Research note. Computer-assisted proof.** This extension uses the [projective exclusion](UNRESTRICTED.md) and its finite checks. Neither the classification nor the final column searches have been fully verified in Lean. Our main reduction of arbitrary to projective columns is [catalogue-free](REPETITIONS.md). Sections 1–2 below provide two computational cross-checks of the product form. Section 3 is the common contradiction, with its table bound formalized in [Projection.lean](Projection.lean).

**Theorem.** A binary linear code of length 48 with all nonzero weights in $\{20,24,28\}$ has dimension at most eight. The maximum remains eight if all three weights must occur. No condition on automorphisms or support is required.

The [third moment](PROOF.md) gives the upper bound nine even with zero columns. The [eight-row generator](Witness.lean) attains dimension eight, is projective and realizes all three weights. In fact every code of dimension at least nine contains a nine-dimensional subcode with the allowed weights. Thus it suffices to exclude dimension nine even without the third moment.

## 1. Repeated columns force a particular cubic sign

Identify the message space with $V=\mathbb F_2^9$. Write $d_i\in V^*$ for the 48 columns, with multiplicity. Put $A(x)=\sum_i(-1)^{d_i(x)}$ and $F(x)=(-1)^{\mathrm{wt}(x)/4}$. As in [the projective reduction](UNRESTRICTED.md), the exponent has degree at most three and
$$
A^2=32-32F+2304\,1_{\{0\}}.
$$
These identities allow arbitrary multiplicities. Let $t$ count unordered pairs of distinct positions with equal columns. Let $m(v)$ count unordered pairs with sum $v\ne0$. Taking the unnormalized Walsh transform gives
$$
W_F(0)=-184-32t,\qquad W_F(v)=72-32m(v)\quad (v\ne0).
$$
In fact the squared character sum counts $48+2t$ ordered pairs at frequency zero and $2m(v)$ elsewhere, each with factor 512. Thus $F$ has $164-16t$ positive entries.

Assume $t>0$. The [main argument](REPETITIONS.md) gives the product form with all three centers zero, so the reader may go directly to section 3. For a computational cross-check use the orbit verification and the residue and rank filters of sections 2–3 of [the projective calculation](UNRESTRICTED.md). The residue modulo 16 is unchanged. For a cubic part $T$, let $r(u)$ be the rank of its contraction by $u$. The autocorrelations $R(u)=\sum_xF(x)F(x+u)$ satisfy
$$
216^2\le W_F(0)^2=\sum_uR(u)\le\sum_u512\cdot2^{-r(u)/2}.
$$
The existing filter retains every orbit reaching $184^2$, so it also covers this higher threshold. Only orbit 151 reaches $216^2$, with equality. Its masks 74, 161 and 276 partition the nine variables into three triples. It follows that $t=1$ and every $R(u)$ takes its positive upper bound.

For $u$ supported on a single triple, the derivative $F(x)F(x+u)$ has a polar form whose radical contains the other two blocks. Translation along that radical changes the derivative by a constant sign. A negative sign would make its sum zero. Thus each such derivative depends only on its own block. Moving from the origin one block at a time now gives a product of three signs on three bits. Each block has a nonzero cubic term, so neither constant sign is possible and its sum has magnitude at most six. Since the product of the sums is $-216$, all three magnitudes equal six. Each sign is constant apart from one point. With $g(y)=1-2\,1_{\{y=0\}}$ we have
$$
F(x)=-\prod_{i=1}^3 g(x_i+c_i).
$$

## 2. A separate check using the Reed–Muller weight enumerator

This route replaces only the classification in section 1. The indicator of $F=+1$ is a Boolean polynomial of degree at most three. The [published weight enumerator of RM(3,9)](https://langevin.univ-tln.fr/project/cubics/rm-3-9.txt) excludes all nonnegative weights $164-16t$ with $t\ge2$. Its coefficient at 148 is
$$
12590654537544499200=\frac{512\,|\mathrm{GL}(9,2)|}{6\cdot168^3}.
$$
This is precisely the size of the affine orbit of the positive set of $-\prod_i g(x_i)$. To see this, each nonzero contraction within a block of the top alternating form has rank two. Ranks add across blocks. Hence the rank-two directions are the union of the three punctured blocks. These blocks can be recovered as the maximal subspaces all of whose nonzero vectors have rank two, since summing vectors from two different blocks gives rank four. A stabilizing affine map therefore permutes the blocks in its linear part. Every such block permutation with invertible block maps preserves the sign. No nonzero translation preserves it, since all factors of its Walsh transform are nonzero everywhere. The stabilizer has order $6\cdot168^3$. The orbit exhausts the enumerator coefficient. This gives the same product form after a linear change of coordinates. See [Brier and Langevin](https://doi.org/10.1109/ITW.2003.1216724) for the underlying cubic enumeration.

## 3. A two-block projection contradiction

At a nonzero frequency supported on block $i$ alone, the transform of the product is $72(-1)^{v_i(c_i)}$. Only $+72$ is congruent to 8 modulo 32. Thus all $c_i=0$, and $m(v)=0$ for every such frequency. In particular two columns with different **values** cannot agree on two blocks. Equal values at distinct positions are still possible at this step.

Project the multiset of columns onto its first two blocks. The $8\times8$ table $N_{ab}$ of multiplicities has one entry equal to two, say at $(r,s)$, and all other entries at most one. Indeed a collision in this projection forces equal columns, and $t=1$. Whenever $x_1,x_2$ are both nonzero, $F(x_1,x_2,0)=1$, so $A(x_1,x_2,0)=0$. These are exactly the mixed Walsh coefficients of $N$. Fourier inversion gives a sum of a row function and a column function, hence
$$
N_{ab}+N_{rs}=N_{as}+N_{rb}.
$$
For $a\ne r,b\ne s$ the right side is at most two. Nonnegativity forces $N_{ab}=0$. The total is at most $2+7+7=16$, contrary to 48.

## 4. Removing zero columns and a consequence

We have proved $t=0$. Choose $h$ outside the 48 columns and replace each $d_i$ by $d_i+h$. The new columns are distinct and nonzero. The new character sum is $(-1)^{h(x)}A(x)$, so the allowed nonzero weights and injectivity are preserved. This contradicts the computer-assisted projective exclusion. In particular the theorem does not rely on deducing any additional symmetry.

**Corollary.** Doubly even binary codes of length 48 containing the all-one word and having minimum distance at least 20 have maximum dimension nine. Restrict to the kernel of any one coordinate. This removes one dimension and excludes the all-one word. Complementation bounds every remaining nonzero weight by 28. Apply the theorem and use [the all-one extension](SelfComplementary.lean) for equality.

The corollary concerns arbitrary parent codes. Earlier work on [subcodes of the extended quadratic residue code](https://arxiv.org/pdf/1203.1527#page=16) has a specific parent. The projective parameter is listed in [Kiermaier et al., Table 1](https://doi.org/10.1007/s10623-022-01118-z). No priority or new equivalence class is claimed.

## Reproduction

Run `bash unrestricted/replay.sh --finite` from the repository root to regenerate and compare the orbit, sign and column searches. Run `python3 -B repeated.py` to check the higher threshold, enumerator arithmetic, product transform, and final projection bounds. The second script reads the expected report, so rerun the first command to check the report itself. The article supplies the logical deductions between these checks. The older common-period theorem has a separate, unconditional Lean proof. OpenAI Codex assisted with the argument and verification.

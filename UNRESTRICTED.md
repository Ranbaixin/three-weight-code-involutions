# No projective binary [48,9] code with nonzero weights in {20,24,28}

**Computer-assisted result.** The maximum dimension of a projective binary code of length 48 with these permitted nonzero weights is **8**, including when all three weights must occur. There is no hypothesis on its automorphism group. We give the reduction, two checks for the classification step and two searches for the column set. The exclusion still relies on finite computations outside Lean.

This is the parameter set with multiplicities $(171,163,177)$ marked open in [Table 1 of Kiermaier, Kurz, Solé, Stoll and Wassermann](https://epub.uni-bayreuth.de/id/eprint/7176/1/s10623-022-01118-z.pdf#page=10). The eight-dimensional lower bound was already known. The [explicit witness](Projective.lean) realizes all three weights. The upper bound of nine before this calculation follows from the [third moment](Reduction.lean), which even allows repeated or zero columns. Projectivity matters in the following step.

## Reproduction and proof boundary

Run `./unrestricted/replay.sh` in the repository after `lake exe cache get`. The options `--finite` and `--lean` run the arithmetic checks and the kernel checks separately. The former needs Bash, Python 3.10+ and a C++20 compiler. It works offline without a Lean installation. Compare the [exact report](unrestricted/expected.txt). Program failures, unexpected survivors and mismatched counts give a failing exit status.

The declaration [`ThreeWeight.Unrestricted.exclusion_of_checks`](Certificate.lean) takes two mathematical hypotheses. Neither is a new axiom. The same hypotheses give `maximum_of_checks` and `three_weight_maximum_of_checks`. They remain **unproved in Lean**.

| Hypothesis | Exact mathematical task | External check |
|---|---|---|
| `Coverage` | Every cubic sign on nine bits of sum $-184$ is an affine change of one of eight explicit inputs | Sections 2–3 and the independent count in Section 4 |
| `NoColumns` | The single explicit sign `model` admits no lift to 48 distinct nonzero columns | Sections 5–6 |

The Lean files prove [the two-way reduction](Unrestricted.lean), [the correlation bound](Radical.lean), [the layer identities](Layers.lean), [the required individual Walsh coefficients by kernel evaluation](NormalForm.lean), and [the reduction from eight affine families to one linear normal form and the final implications](Certificate.lean). A clean axiom report on a theorem with hypotheses does not discharge the hypotheses. The earlier result [under a common cycle length](PROOF.md) remains an unconditional Lean theorem.

## 1. The square of a character sum

Write $V=\mathbb F_2^9$. The message map has 48 distinct nonzero coordinate forms $D\subset V^*$. Put $\chi_v(x)=(-1)^{v(x)}$ and let $w(x)$ be the weight of the encoded word. Define

$$
A(x)=\sum_{v\in D}\chi_v(x)=48-2w(x),\qquad F(x)=(-1)^{w(x)/4}.
$$

For nonzero messages the permitted values of $A$ are $8,0,-8$. Thus

$$
A^2=32-32F+2304\,1_{\{0\}}.
$$

Conversely a sign and 48 such coordinate forms satisfying this identity give an injective encoder with the required weights. A nonzero message in the kernel would have $A^2=2304$. This proves the equivalence used by `exists_iff`.

The exponent of $F$ has Boolean degree at most three. Indeed for a sum of message basis rows, the weight is the sum over nonempty subsets of those rows of $(-2)^{k-1}$ times their intersection size, with $k$ the subset size. Each single row has weight divisible by four and each pair has even intersection by polarization. Divide by four and reduce modulo two. Only terms with $k\le3$ remain. Equivalently, all first multiplicative derivatives are quadratic signs. In the other direction, if the first derivatives are quadratic, all fourth differences of the exponent vanish. The coefficient of any square-free monomial of degree at least four is an iterated coordinate difference at zero and is therefore zero.

Use the unnormalized transform $W(v)=\sum_x F(x)\chi_v(x)$. The transform of $A^2$ counts ordered column pairs with sum $v$, multiplied by 512. There are 48 diagonal pairs at zero. For $v\ne0$, write $m(v)$ for the number of **unordered** pairs with that sum. Consequently

$$
W(0)=-184,\qquad W(v)=72-32m(v)\quad(v\ne0).
$$

The sign is positive on 164 messages including zero. At every frequency $W\equiv8\pmod{32}$ and $W\le72$. In particular neither $104$ nor $-104$ is possible.

## 2. Covering the degree-three parts

Write $F=(-1)^p$. Under an invertible linear substitution the degree-three part of $p$, taken modulo terms of degree at most two, transforms as an alternating three-form $T$. To see this, substitute linear forms in a product of three distinct coordinates. The coefficient on three distinct new coordinates is a determinant in characteristic two. Repeated coordinates reduce the degree. The same $T$ is the third additive difference of $p$.

[`burnside.py`](unrestricted/burnside.py) computes the orbit count from scratch. Rational canonical form labels each conjugacy class by partitions $\lambda$ for the monic irreducible polynomials other than $X$, with degree-weighted size 9. For one polynomial of degree $d$ let $q=2^d$, and let $m_r$ be the multiplicity of part $r$. Its factor in the centralizer order is

$$
q^{\sum_{a,b\in\lambda}\min(a,b)}
\prod_r\prod_{j=1}^{m_r}(1-q^{-j}).
$$

Here the sum uses ordered pairs of parts with multiplicity. A homomorphism between blocks of lengths $a,b$ has $q^{\min(a,b)}$ choices. Reduction modulo the polynomial gives a block triangular map by length, with free diagonal blocks of sizes $m_r$. Invertibility is equivalent to invertibility on that quotient, since the polynomial acts nilpotently on this primary component. The product is the fraction of invertible choices. Different primary components do not mix.

The 490 class sizes add to $|GL(9,2)|=699612310033197642547200$. For each class the script computes the dimension of the fixed space of the induced action on the 84 cubic monomials by binary elimination. Burnside's average of the fixed-space cardinalities gives **349** orbits.

[`forms.txt`](unrestricted/forms.txt) uses one decimal index followed by an increasing list of masks, bit zero first. A mask denotes the product of the selected variables. [`catalogue.py`](unrestricted/catalogue.py) shows that these 349 entries are inequivalent. For a vector $u$ let $r(u)$ be the rank of $T(u,\cdot,\cdot)$. The following statistics are preserved under a linear change of variables.

1. Give $u$ the color comprising its rank and the autocorrelation at $u$ of $v\mapsto 2^{3r(v)}$, scaled by 512. Compare color histograms.
2. For ties, include the histogram of colors in the kernel of each contraction, together with the color of its defining vector.
3. For the remaining ties use ordered pairs $u,v$ of rank four. Take the histogram over these pairs of $r(u+v)$ together with the histogram over $w$ of the four ranks at $w,w+u,w+v,w+u+v$ and the bit $T(u,v,w)$.

The correlations and all histogram keys are exact integers. There are no unresolved ties. This proves coverage without assuming that a supplied list is complete.

The count agrees with [Brier and Langevin, ITW 2003](https://doi.org/10.1109/ITW.2003.1216724). Their [public data](https://langevin.univ-tln.fr/project/cubics/) guided the exploratory computation. We produced 330 representatives locally by constructing and changing sparse forms. The last 19 are sparse changes of basis of entries 2, 10, 25, 26, 161, 200, 223, 230, 239, 250, 260, 274, 282, 290, 301, 317, 329, 344 and 346 in our indexing of that list. The downloaded file had SHA256 `c2ea3dd3bab2833596cdd83376b5289257fd20a91c435a080abd8f5902718f17`. No download or random generation is required to reproduce the proof.

## 3. Low-degree terms

The residue $W(0)\bmod16$ depends only on the cubic part. Expand the sign as a product of $1-2M$ over monomials $M$. A product of $k\ge4$ selected terms vanishes modulo 16. If $1\le k\le3$ and one monomial has degree at most two, their union uses at most $3k-1$ variables. Summing over nine bits gives divisibility by $2^{k+9-(3k-1)}$, hence by 16. This retains 124 orbits.

Let $R(u)=\sum_x F(x)F(x+u)$. Then $\sum_uR(u)=184^2=33856$. For each $u$ the sign $Q(x)=F(x)F(x+u)$ is quadratic with polar form $T(u,\cdot,\cdot)$. Squaring its sum and summing derivatives of $Q$ gives zero off the radical by character cancellation. On the radical the derivative is constant. A constant $-1$ forces $\sum Q=0$ by translation. Therefore $R(u)=0$ or $R(u)^2=512\cdot 2^{9-r(u)}$. In particular

$$
33856\le\sum_{u\in V}512\cdot 2^{-r(u)/2}.
$$

Seven orbits remain. The first three columns below are the input to [`spectra.cpp`](unrestricted/spectra.cpp). The fourth counts signed affine choices of sum $-184$ after normalizing translations. The final column counts those admitting a center with all required Walsh coefficients and positive sign at zero.

| Index | Upper bound | Cubic masks | Sum matches | Accepted |
|---|---:|---|---:|---:|
| 1 | 34624 | 7 19 21 42 50 52 67 140 304 | 1 | 1 |
| 16 | 40000 | 37 74 290 400 | 3 | 0 |
| 35 | 34112 | 7 81 137 162 268 289 | 1 | 0 |
| 60 | 36416 | 13 26 193 273 292 | 3 | 0 |
| 151 | 46656 | 74 161 276 | 0 | 0 |
| 217 | 33984 | 25 100 112 131 137 262 392 | 0 | 0 |
| 231 | 38592 | 26 97 140 262 274 400 | 0 | 0 |

Here is why the low-degree enumeration is exhaustive.

* For a fixed reference exponent, translation by $a$ changes its quadratic coefficients by contraction with $a$. Translating any lower-degree correction changes that correction only by an affine term. The program finds nine independent pivot pairs among the first eight variables, using a shear of the last variable by a linear form in the first eight if necessary. Independence is checked by elimination. A suitable translation zeros all nine pivot coefficients of the **correction** simultaneously.
* Of the 28 pairs in the first eight variables, 19 are now free. The program visits all $2^{19}$ choices in reflected Gray order. On the two halves with last bit fixed, the remaining eight mixed terms and the ten affine terms give **independent affine corrections**. Indeed the first eight linear coefficients and the constant give the first half. The eight mixed coefficients and the last linear coefficient give the change on the second half.
* If the half transforms are $P,Q$, each choice has total $\pm P(i)\pm Q(j)$. The only preliminary skips use absolute maxima too small to reach 184. Every exact match is recorded in the original coordinates by Boolean Möbius inversion. The resulting eight mask lists are checked against [`mass.py`](unrestricted/mass.py) and the Lean input.
* A translation of the argument multiplies a Walsh coefficient by a character of its frequency. For each basis frequency at most one sign gives residue 8 modulo 32. These nine signs force the center. Test the entire transform at that center, including the bound 72, and test the sign at zero. The shear is then undone. No affine change of the column problem has been inferred from a translation of messages.

The final representative has an especially simple expression. Interleave the low six bits as $X_0,Y_0,X_1,Y_1,X_2,Y_2$, with the high three denoted $t$. Write $z$ for the interleaved bits and $h_i(z)=(1+X_i)(1+Y_i)$. Define a Boolean polynomial, with arithmetic modulo two,

$$
P(z,t)=1_{\{X=0\}}+1_{\{Y=0\}}+\sum_{i=0}^2(1+t_i)h_i(z),
\qquad F_*(z,t)=2P(z,t)-1.
$$

Here $P$ indicates a positive sign. Its complement is the exponent of $F_*$. In the search coordinates the centered exponent at $t=0$ is the truth table `0xefe0fbf4efd33804`, with bit $z$ representing input $z$. The linear substitution $t_0\gets t_0+X_1+X_2$, $t_2\gets t_2+Y_0+X_1$ relates the two descriptions. All 512 entries are compared explicitly.

The seven other uncentered signs have a Walsh coefficient $-104$, respectively at frequency masks $32,2,2,1,1,1,1$. This excludes every affine image since a linear change permutes the frequencies and a translation can only flip a sign. For $F_*$ the nine basis coefficients are $72,72,72,72,72,72,40,40,40$. Negating any of these violates the residue. Thus the only viable family has **linear** normal form $F_*$. Lean verifies these sixteen coefficients by kernel reduction and proves this implication as `Spectrum.normalize`.

## 4. An independent count for coverage

This shorter check uses the [published coefficient of weight 164 in RM(3,9)](https://langevin.univ-tln.fr/project/cubics/rm-3-9.txt). The full check in Sections 2–3 is independent of that coefficient.

Start with the eight explicit polynomials in [`mass.py`](unrestricted/mass.py), before the final change to $F_*$. For each polynomial the script counts 164 positive signs. Within each fixed cubic part all translates of all listed polynomials are distinct, checked as full truth tables. [`mass.cpp`](unrestricted/mass.cpp) calculates the order of each cubic stabilizer by choosing images of an ordered basis. A candidate must extend the previous images independently, preserve the contraction ranks throughout the enlarged span and preserve all basis triples. Every stabilizer element passes these tests. At full depth the triple tests imply equality of the trilinear forms by multilinearity.

The four stabilizer orders are $768,82944,8064,4608$. As these differ, the leading parts are in four different orbits. Over any fixed leading part in each orbit, applying one invertible substitution carries all the distinct translates to distinct functions with that leading part. Consequently the number already accounted for is at least

$$
512\,|GL(9,2)|\left(\frac1{768}+\frac3{82944}+
  \frac1{8064}+\frac3{4608}\right)
=756987922760787925401600.
$$

This is exactly the published coefficient, applied to the indicator $(1+F)/2$. Hence these eight families exhaust the allowed sum. The check also computes the Walsh coefficients by direct summation and tests every translation. It finds the same single centered table.

## 5. Can the sign come from columns?

The Walsh histogram of $F_*$ alone raises no contradiction.

| $W$ | $-184$ | $-56$ | $-24$ | $8$ | $40$ | $72$ |
|---|---:|---:|---:|---:|---:|---:|
| Frequency count | 1 | 6 | 151 | 303 | 45 | 6 |

Group the columns $(v,b)$ by their high three bits $b$. For $D_b\subseteq\mathbb F_2^6$ let $a_b(z)=\sum_{v\in D_b}(-1)^{v\cdot z}$. Inversion on the three high bits gives

$$
8a_b(z)=\sum_t A(z,t)(-1)^{b\cdot t}.
$$

Translating all the columns by a fixed vector multiplies $A$ by a character and preserves its square and distinctness. We permit a zero column after this step, which enlarges the search. Translation is a normalization of the **column set**, independent of the earlier discussion of translations of messages.

At $z=0$, $A(0,0)=48$ and the only other nonzero entries have $t=1,2,4,7$, each equal to $\pm8$. Use a high-bit translation to set the first three to $-8$. The last is then free. This gives the following layer sizes in increasing tag order.

| $A(0,7)$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $-8$ | 2 | 6 | 6 | 6 | 6 | 6 | 6 | 10 |
| $+8$ | 4 | 4 | 4 | 8 | 4 | 8 | 8 | 8 |

A further low-bit translation puts zero in $D_0$. For each $z\ne0$ the entire row $(a_b(z))_b$ belongs to the following table of at most 256 rows. Independently set $s_t=0$ where $F_*(z,t)=1$, and $s_t=\pm1$ elsewhere, then take $a_b(z)=\sum_t s_t(-1)^{b\cdot t}$. This follows by taking $s_t=A(z,t)/8$. The use of independent tables for different $z$ only relaxes the conditions.

The search uses these consequences.

* The support at fixed nonzero $z$ is empty, an affine plane of size four, or the full set of size eight. At $z=21,42$ the support is empty. Every layer is therefore balanced on both of these characters.
* For $h=h(z)\ne0$ the support is a plane, $|a_b(z)|\le4$ and $a_{b+h}(z)=-F_*(z,0)a_b(z)$. This follows by multiplying the character by $(-1)^{h\cdot t}$ on the support.
* All $a_b(z)$ agree modulo four. On a plane or the whole space a character takes the value $-1$ an even number of times. Changing signs in a sum of that even number of odd integers changes the total by a multiple of four. The sizes also agree modulo four. Hence the parities of $(|D_b|-a_b(z))/2$ are equal across $b$ at every $z$. Equivalently all layers have the same vector sum (bitwise XOR).
* No two columns in one layer differ in a single bit. Each of these six frequency masks has Walsh value 72 and hence pair count zero.

[`direct.cpp`](unrestricted/direct.cpp) generates subsets, including the larger layers themselves. For size $n$, take $n/2$ points in each half cut out by mask 21, reject unit differences and enforce balance for mask 42. This covers every allowable subset. Index a subset by its XOR and up to fifteen forced character values given by the paired-layer equation. The index is only a lookup optimization. On every match test the full prefix against the projected row table at **all 63** nonzero frequencies. A table entry uses even digits between $-8$ and $8$, encoded in base nine after shifting and halving. The counts below include each prefix that passed every such test.

| Size of $D_0$ | Add 0 | Add 1 | Add 2 | Add 4 | Add 3 | Add 5 | Add 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 16 | 2552 | 53312 | 290304 | 11520 | 768 | **0** |
| 4 | 3589 | 19808 | 90528 | 274176 | 2048 | **0** | — |

For example, in the first case there are 768 assignments of the first six layers passing the tests. None permits a seventh. Since every putative full column set has such prefixes, **neither size profile is realizable**. This proves the computational exclusion.

## 6. A second column search

[`inverse.cpp`](unrestricted/inverse.cpp) works in the coordinates before the final shear and uses the truth table from Section 3. It computes the 512 Walsh coefficients by direct summation. It generates the first four layers in sorted point order, taking the least mask of a translate of $D_0$ containing zero. The XOR condition still holds since the sizes are even. The program tests the row table and additional pair budgets from Section 1. Within-layer pair counts may be added over all chosen layers. For two different layers the cross counts alone cannot exceed the corresponding global counts.

There are also simple bounds from the eight-point Parseval identity $\sum_b a_b(z)^2=8|\operatorname{supp}s|$. On a plane, absolute value four can occur only on one pair $\{b,b+h\}$, since that pair uses the whole energy 32. Otherwise at most one value can have magnitude at least six, since $2\cdot36>64$.

To extend a prefix, first consider layer 3 and then layer 5. The possible values of each missing coefficient agree modulo eight, tested explicitly on each remaining row list. One can also see this by comparing two sign assignments with the same four initial entries. Their half-difference $d_t$ satisfies $\sum_t d_t=0$ and $\sum_t d_t t_i=0$ for all three bits. Use $(-1)^{b\cdot t}\equiv1-2\sum_i b_it_i\bmod4$.

Write the possible coefficients as $v_z=c_z+8q_z$. A fixed coefficient uses $q_z=0$. Two adjacent choices use $q_z=0,1$. For the full span from $-8$ to $8$, use center zero and allow $q_z=-1,0,1$, later retesting membership. Set $v_0$ to the required layer size. For every mask $M$ of at most two bits,

$$
2^{6-|M|}\ \Big|\ \sum_{z\supseteq M}v_z,
$$

because the sum of each character over that coordinate face is zero or plus or minus its size. This gives 22 linear equations for $q$ modulo two. The solver reduces columns over the binary field and records a kernel vector with a new last bit for each dependent column. It enumerates the resulting affine space in Gray order and both signs for every odd ternary choice. The unnormalized inverse transform must have entries in $\{0,64\}$. Recover the subset, recompute its transform and restrict all row tables before the next step.

| Size of $D_0$ | Four layers | Add 3 | Add 5 |
|---|---:|---:|---:|
| 2 | 59136 | 1792 | **0** |
| 4 | 64128 | **0** | — |

The two algorithms share the mathematical square identity and the normal form. Their prefix counts differ because the second also normalizes translations of the first layer and applies additional necessary conditions. They agree on nonexistence.

## Scope

This rules out the projective table entry, including codes with trivial or mixed-cycle automorphism groups. It does not exclude an arbitrary nonprojective code of dimension nine or change an ordinary minimum-distance record. The proof is a research result subject to review. The external checks are reproducible arithmetic programs. Completing the two declarations `Coverage` and `NoColumns` inside the kernel is a further formalization task.

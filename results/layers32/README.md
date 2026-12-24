# Extendible binary codes of length 32, their covering layers and their parents

## Scope and main result

All codes are binary linear subspaces on the **same 32 labelled
positions**. Write $d(C)$ for the minimum nonzero weight and
$R(C)=\max_y\min_{c\in C}\operatorname{wt}(y+c)$.
Equivalence always means a coordinate permutation. A *parent* is an
eleven-dimensional code of minimum distance at least 12. A ten-dimensional
code is *extendible* if a parent contains it. This changes the dimension
without adding positions.

For every ten-dimensional code of minimum distance at least 12, we prove
$R(C)\leq12$, with equality precisely for the extendible codes.
The codes attaining equality form **nine** permutation classes. Four omit
the all-ones word and five contain it. The number $t(C)$ of four-subsets meeting the support
of **every** word of weight 20 distinguishes the nine classes. The weight
enumerator alone does not even decide extendibility. We also count the
parents of each labelled code, determine the distance layers of each
parent and count all other parents meeting it in dimension ten.

No hypothesis excludes zero or repeated columns.
Subspaces of smaller covering radius lie outside this classification.

## Parent coordinates and the minimum supports

The included length-32 library proves, starting from distance and
dimension, that there are exactly two parent classes. Both contain the
all-ones word. For each, the coefficients of the weight enumerator in
degrees 0, 12, 16, 20 and 32 are 1, 496, 1054, 496 and 1.
Their permutation groups have order 4960. The representatives $D_e$
use $e=3,5$ and the following words, with the field written in its
binary polynomial basis modulo $X^5+X^2+1$.

$$
   x\longmapsto c+a\cdot x+b\cdot x^e,
   \qquad x\in\mathbf F_{32},\quad c\in\mathbf F_2,\quad
   a,b\in\mathbf F_2^5 .
$$

Products and powers of field elements use the field operations. A dot
denotes the ordinary binary pairing of coordinate bits. The Lean proof
uses explicit binary rows. No classification theorem from the literature
or external program is assumed.

Here is a derivation of the design parameters using complements. The
kernel of a linear form nonzero on the all-ones word is a complement.
A coordinate kernel contains 310 minimum words, and every other such
kernel contains 246. This follows from the two possible complement
enumerators and the zero-coordinate criterion in the included proof.
Thus 186 minimum supports contain any specified point. For distinct
$i,j,k$ the sum of the three coordinate forms is not a coordinate
form, by the distinctness of the parent columns and their unordered
pair sums. Exactly 246 minimum words have even parity on these points.

Fix distinct $i,j$. Summing the even-parity counts over all $k$
gives $30\cdot246+2\cdot310=8000$. A minimum word contributes
20 when its entries at $i,j$ agree, and 12 otherwise. There are
therefore 240 words with distinct entries, giving pair incidence
$(2\cdot186-240)/2=66$. The number of odd triples among minimum
words for a fixed triple is $496-246=250$. Expanding parity by
inclusion and exclusion gives $250=3\cdot186-6\cdot66+4\lambda$,
so $\lambda=22$.

The 495 other minimum supports meet a fixed one in 2, 4 or 6 positions.
The zeroth, first and second factorial moments, using the point and pair
counts above and removing the fixed support, give respective frequencies
60, 255 and 180. Consequently any word of weight 12 is a sum of two
minimum words in 180 ordered ways. Indeed, for a fixed word $x$,
the other summand $x+y$ has weight 12 exactly when the minimum word
$y$ meets the support of $x$ in six positions. Complementing a weight-20 word
reduces its corresponding count to the intersection number at two,
namely 60. For a word of weight 16 the intersections with a minimum
support have size 4, 6 or 8. Summing $(m-4)(m-6)$ over the
intersection sizes $m$ gives $8\cdot120$, so there are 120
ordered expressions. Finally the all-ones word is the sum of a minimum
word and its weight-20 complement. The minimum words span the parent.

## Coset leaders

For a parent the quotient has $2^{21}$ elements. The entries in
the next table count **cosets**.

| minimum weight | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cosets | 1 | 32 | 496 | 4960 | 35960 | 201376 | 691920 | 842208 | 320199 |

Up to weight five, distinct errors belong to different cosets. Six-sets
in a common coset are disjoint and there cannot be four, since their
sum would be a word of weight 24. Ordered distinct pairs in one coset
number $496\binom{12}{6}=458304$. Ordered distinct triples number
$496\cdot180=89280$, by the bijection sending $(A,B,C)$ to
$(A\cup B,A\cup C)$. The intersection recovers $A$.
Conversely, the two minimum supports with intersection of size six give that intersection
and the two set differences, all in the same coset.
Together with $\binom{32}{6}=906192$, these counts give 492528,
184512 and 14880 cosets with one, two and three minimum representatives.

For completeness, the odd-vector bound uses finite certificates for
the two parents. Enlarge each parent by the sums of three tables of
32 words. The proof checks closure of this set $H$ under addition,
a coordinate rotation fixing zero and cycling all other points, and a
parent automorphism taking zero to one. For every $j$ a checked
index $k$ gives $e_j+e_1+e_0+e_k\in H$, where $e_i$ is a
unit vector. Membership of $y$ in the union of the $e_j+H$ is
therefore preserved by adding $e_1+e_0$, and by rotation also by
adding any $e_j+e_0$. This covers every odd vector. The same
permutations move the distinguished unit vector to $e_0$. Modulo the parent,
rotation reduces the first table index to zero or one. For each of the
$2\cdot32^2$ remaining triples the certificate exhibits an actual
parent word at distance at most seven. The argument uses coverage
and allows repetitions in the tables.

Every even vector has an odd neighbour, so its distance is at most
eight. Adding a fixed unit interchanges even and odd cosets.
Subtracting the lower layers from these halves gives the last two entries.
In particular the radius is eight.

## The last layer in dimension ten

Suppose a coset $y+C$ has minimum weight at least 12. Adjoining
$y$ gives a parent. Conversely, each parent containing $C$ has just
one nontrivial coset modulo $C$, of minimum weight at least 12. A minimum strictly above 12 is impossible,
since then all minimum words of that parent would belong to $C$,
contradicting the spanning result. This proves the radius criterion.
The constructions are inverse, so distinct farthest cosets at distance
12 count distinct labelled parents.

When $C$ omits the all-ones word, every parent must be
$C+\langle\mathbf 1\rangle$. Such a parent exists exactly when
the nonzero weights of $C$ lie in $\{12,16,20\}$. In this case
a four-set with indicator $y$ gives a coset of minimum four with a
unique leader. Its translate by $\mathbf 1$ has minimum eight
exactly when some weight-20 word avoids that set. Indeed, a
weight-20 word disjoint from the four-set leaves eight uncovered
positions. All shorter words leave at least twelve. In the
absence of a disjoint weight-20 word the translated minimum is even and
at least ten. A value of twelve would give another farthest coset, but
the unique one is $\mathbf 1+C$ by uniqueness of the parent, and
$y\notin C$. Thus $t(C)$ counts the cosets with joint minima
$(4,10)$ under this translation **in these four classes**.

## Hyperplanes and their stabilizers

Write `a0` and `b0` for the least significant coefficient bits.
The following table specifies a representative by a form on the
coefficient space whose kernel cuts out the subcode. In the last row
the code for exponent 3 is equivalent to the code for exponent 5.
The three middle word counts refer to weights 12, 16 and 20. The
order column counts coordinate automorphisms. The last column counts
parents on the given fixed positions.

| exponent | form | t | 12 | 16 | 20 | order | parents |
|---|---|---:|---:|---:|---:|---:|---:|
| 3 | c + b0 | 230 | 246 | 527 | 250 | 5 | 1 |
| 3 | c | 930 | 310 | 527 | 186 | 155 | 1 |
| 5 | c + b0 | 305 | 246 | 527 | 250 | 5 | 1 |
| 5 | c | 1085 | 310 | 527 | 186 | 155 | 1 |
| 3 | a0 | 270 | 240 | 542 | 240 | 10 | 1 |
| 3 | a0 + b0 | 240 | 256 | 510 | 256 | 20 | 2 |
| 5 | a0 | 390 | 240 | 542 | 240 | 10 | 1 |
| 5 | a0 + b0 | 280 | 256 | 510 | 256 | 20 | 2 |
| 3 or 5 | b0 | 160 | 240 | 542 | 240 | 160 | 2 |

For each listed representative the certificate associates to a position
the set of weight-20 words missing that position. A four-set qualifies
exactly when its four sets have empty intersection. Lean verifies the
encoding of all 1024 words, each of the 32 membership masks and the count
over the four-subsets. The invariant is unchanged by permutation. The
last row requires a separate equivalence. In the field labelling above
the linear permutation with images $(1,29,22,17,25)$ on the five
binary basis vectors pulls the exponent-5 cut back to the exponent-3
cut. These two parents are aligned by this permutation before taking
their intersection.

Exactly $2^{11}-1=2047$ nonzero forms define the hyperplanes of a
fixed parent. The 1024 forms nonzero on the all-ones word give the two
complement classes for that parent, with 992 and 32 labelled occurrences.
The other 1023 give the hyperplanes containing the all-ones word. We
explain why just three types suffice for these 1023 hyperplanes of
**each** parent.

First bound the group orders for representatives with forms `a0`,
`a0 + b0` and `b0` by 10, 20 and 160. For generator columns $v_i$,
join distinct positions $i,j$ when $v_i\ne v_j$ and
$v_i+v_j+v_k=v_l$ for some $k\notin\{i,j\}$ and some $l$.
The last index may repeat one of the first two. Automorphisms preserve
this graph and every four-column equation. With $A$ its adjacency
matrix and $B=A^2$, put

$$
 w(r,i)=\sum_j(1+A_{ij})(1+A_{rj})B_{rj}^{\,2}.
$$

For the first two forms the value $w(2,2)$ occurs ten times on the
diagonal. With position 2 fixed, the pairs $(w(i,i),w(2,i))$
distinguish all points except possibly 0 and 1 in the second form.
This proves the first two bounds. For the last form use the exponent-three representative,
carrying the bound to exponent five by the permutation above.
Fix position 0 and then 2. There are at most 32 and 5 choices respectively for their
images. Now $w(0,i),w(2,i)$ restrict the image of 5 to 5 or 26.
The latter contradicts the four-column equations, since
$v_0+v_2+v_{26}=v_{24}$ but $v_0+v_2+v_5$ is not a column.
With 5 fixed as well, the three rows of $w$ distinguish all points.
The Lean certificate verifies each finite test using the actual rows.

Let $s_D(C)$ count labelled hyperplanes in $D$ equivalent to
$C$, and $p_D(C)$ count labelled parents of type $D$ through
$C$. Counting permutations carrying $C$ into $D$ in two ways
gives

$$
 s_D(C)\,|\operatorname{Aut}(C)|=p_D(C)\,4960.
$$

The three cuts have at least one, two and one parents respectively of
the type under consideration. For the middle cut the coordinates 0
and 1 agree on the cut. Swapping them fixes the cut pointwise and moves
the parent, since some parent word separates the two positions and
their difference after swapping would have weight two. Thus the three
class counts in a parent are at least 496, 496 and 31. They are disjoint
by their different values of $t$, and the bounds add to 1023. All
bounds are equalities. This proves exhaustiveness and the exact orders.
The shared row has one parent of each type. Each other row occurs in only
one of the two types.

## Incidence, neighbours and a boundary example

There are $32!/|\operatorname{Aut}(C)|$ labelled codes per row.
The total numbers of extendible codes with one and two parents are
$3040\cdot32!/4960$ and $527\cdot32!/4960$.
Their sum has coefficient 3567. Weighting by the number of parents
gives $3040+2\cdot527=2\cdot2047$, as required.

Two distinct parents with a common ten-dimensional subspace intersect
in precisely that hyperplane. The hyperplanes with a second parent
are the 496 instances of the middle cut and the 31 instances of the
shared cut. Thus each labelled parent has 496 neighbours of its own
type and 31 of the other type.

Finally, take the five coordinate functions, the all-ones row and
the following four rows, with bit zero at position zero.

```
e22e8448  5cf6ca60  6a9a30c0  7d822828
```

Their span has the same weight enumerator as the shared cut, but it
has $t=272$. It cannot be extendible because this value is absent
from the exhaustive table. This comparison proves the failure of a
weight-enumerator criterion and makes no classification assertion
for the remaining nonextendible codes.

## Version history

This version supersedes the [initial public preflight](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1c45b29f30202092f922d24073f77bcde37154f9/results/layers32). Thirteen blank lines around namespace boundaries were removed from the comparison file. All solution modules and all thirty statements are unchanged.

## Reading the Lean statements

The following declarations are in `ThreeWeight.Layers`. Compare
`LayersChallenge.lean` with `LayersSolution.lean`. The latter applies
the underlying proofs in `ThreeWeight.General` to the stated arguments.

| Topic | Declarations |
|---|---|
| Incidence of minimum supports | `Design32.point_design`, `pair_design`, `triple_design`, `intersection_numbers` |
| Sums of minimum words | `Design32.split12_count`, `split16_count`, `split20_count`, `span_minimum` |
| Parent cosets | `Mass32.nearest_counts`, `Odd32.all_odd`, `Deep32.distribution`, `quotient_counts` |
| Four classes omitting the all-ones word | `Deep32.deepest`, `deepest_count`, `Hit32.joint_count`, `complete`, `spectrum`, `zero_criterion` |
| Extension criterion | `Hyper32.all_hyperplanes`, `cover_bound`, `extendible`, `no_constant`, `one_or_two` |
| Classification | `Hyper32.five_classes`, `nine_classes`, `classification`, `catalogue` |
| Labelled codes, example and incidence | `Hyper32.labelled`, `boundary`, `Peer32.degrees` |

The field is binary throughout. `far` expresses a lower bound of twelve
on every nonzero weight. `Liftable` asks for containment in a parent and
`Eligible` fixes dimension ten and that containment. `Member` singles
out the hyperplanes containing the all-ones word. All equivalences use
permutations of the 32 coordinates.

## Reproduction

In the directory of this file run `bash reproduce.sh` with Git, elan,
Bash, GNU coreutils and Python 3 available. The first setup needs
network access to fetch dependencies. The script verifies SHA256,
builds with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, replays all 139 solution
modules with leanchecker, elaborates the independent challenge and audits
all 30 theorem roots. The challenge alone has 30 placeholder proofs.
No solution file imports it. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted.

Thirty changed statements must give thirty specific type mismatches. These alter incidence numbers, representation counts, distance layers, joint distances, the classification, parent multiplicities, labelled counts and the boundary test.
The supplementary tests are in `Negative.txt`. They are excluded
from both import closures. The script does not run Comparator. Use
`comparator.json` with the
[pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
to compare the exports. The local comparison requires the Lean,
con-ron and NanoDa checks. See `VALIDATION.json` for inputs and evidence.

## Prior work and scope

This proof includes the 69 solution modules of the
[length-32 classification](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32) without modification, followed by
70 additional modules. The [companion length-31 proof](https://github.com/Ranbaixin/three-weight-code-involutions/tree/70b018a91c5991613918af09e6b358010a866490/results/short31)
studies the punctured problem and the duals of the parents. It is not
an input. The present classification concerns containment on fixed
positions and the covering radius of ten-dimensional subspaces.

The parent classes, several representatives, the parent radius and
the minimum-support design parameters have earlier sources. Our
argument also separates two codes of the same weight distribution.
We make no priority claim for individual matrices, the designs, the
radius of the parents or the classification of external flats. Here
are direct comparisons. Further references for the included library
are recorded in `formalization.yaml`.

* C. Ding, C. Li, [Infinite families of 2-designs and 3-designs from linear codes](https://arxiv.org/abs/1607.04813v1). Theorem 15 and the family at the end of Section 5 cover the minimum-support designs. The proof here derives the local incidence numbers from coordinate kernels.

* D. E. Downie, N. J. A. Sloane, [The Covering Radius of Cyclic Codes of Length up to 31](https://neilsloane.com/doc/Me120.pdf). The radius seven entries at length 31 in Table I already give the radius of the parity extensions by a counting lower bound. We prove the distance distribution with checked finite witnesses.

* T. Baicheva, [The Newton radius and covering radius of some binary and ternary linear codes](https://www.moi.math.bas.bg/~tsonka/nutable.pdf). Table 1 gives Newton data for the punctured parents. The present counts of six-sets are derived by incidence arguments on the extended codes.

* F. Freibert, J.-L. Kim, [Optimal Subcodes of Self-Dual Codes and Their Optimum Distance Profiles](https://arxiv.org/abs/1203.1527v4). Section 5.4 gives two parent matrices with a common ten-dimensional subcode. Their intersection exemplifies the shared class.

* Y. Yang, W. Qiu, [Construction and Weight Distributions of Binary Linear Codes Based on Deep Holes](https://doi.org/10.4236/am.2023.1410040). Theorem 10 and Example 4 concern a construction with the distribution occurring in three of the five classes containing the all-ones word.

* R. Shaw, J. G. Maks, N. A. Gordon, [The classification of flats in PG(9,2) which are external to the Grassmannian G1,4,2](https://doi.org/10.1007/s10623-004-4855-6). Abstract consulted. External flats are relevant to codes between first- and second-order Reed–Muller codes. No classification assumption is imported.

* D. B. Jaffe, [Optimal binary linear codes of length ≤ 30](https://doi.org/10.1016/S0012-365X(99)00135-1). The publisher abstract reports the two binary [32,11,12] codes. We have used the abstract for attribution only.

* I. Bouyukliev, E. Jacobsson, [Minimum lengths for codes with given minimal primal and dual distance](https://www.moi.math.bas.bg/oc2009/a4.pdf). Page 23 gives the two parent classes, their enumerator and group orders, and two length-31 classes. We prove the parent classification without a classification table.

* T. P. Berger, P. Charpin, [The permutation group of affine-invariant extended cyclic codes](https://doi.org/10.1109/18.556607). Proposition 5 at binary extension degree five implies the two parent groups agree under the field labelling. We use six-position checks and finite permutation actions.

* A. E. Brouwer, [The [32,10,12] TFCI code](https://aeb.win.tue.nl/codes/tfci/tfci.pdf). Deleting the final generator in the two arrays on page 3 gives examples matching both complement orbits for the exponent-five parent. The TFCI code itself includes the all-ones word.

## Attribution

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
DeepSeek Flash suggested an index-swap argument used in the earlier
library. OpenAI Codex developed the covering, incidence and extension
proofs and carried out the independent agent reviews.

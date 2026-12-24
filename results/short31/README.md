# Optimal binary linear codes of length 31, their extensions and duals

At length 31 and minimum distance at least 12, the largest possible
binary dimension is 10. Every code attaining it has weight enumerator

    1 + 310 z^12 + 527 z^16 + 186 z^20.

There are exactly two classes under permutations of the coordinates.
Each has an automorphism group of order 155, admits a cyclic labelling
and contains six different subspaces invariant under the fixed standard
shift. The covering radius is 11. The deepest words form a single coset.

We prove these conclusions starting with arbitrary binary subspaces.
In particular we allow unused and repeated coordinates, and prove that
neither can occur at equality. The proof includes a classification of
the length-32 parents. The last part gives the dual spectra, designs
and covering radii in both lengths.

## Why distance alone forces the three weights

Write A(w) for the number of words of weight w. Write K_j(w) for the
coefficient of t^j in (1−t)^w (1+t)^(n−w). Summing over the code gives
a nonnegative number. In fact, for each set of j positions the associated
sign character sums to zero unless the sum of the selected coordinate
functionals vanishes. In the latter case its sum is the code size.

If x has weight b with 0 < b < 2d, project onto its zero positions.
The kernel is {0,x}, since two other lifts of zero would be nonzero
words whose weights sum to b. Any residual word of weight r has two
lifts with weights summing to b+2r. The residual distance is at least
d−⌊b/2⌋.

### A small residual

There is no even [13,5] code of distance at least 6. A word of weight
10 would give a four-dimensional residual of length three. At most one
word has weight 12. Put F = 13−2w. The sum of F²+2F = 13+2K₁+2K₂ is at
least 13·32. Its values at weights 0, 6, 8 and 12 give an upper bound
195+30·3+99=384, a contradiction.

In an even [17,8] code of distance at least 6, every four coordinate
functionals are independent. Otherwise shortening there leaves at least
five dimensions on 13 positions. The first four nonconstant Krawtchouk
sums therefore vanish. At length 17 use the identities

    Q = 2(6−w)(8−w)(10−w)(12−w) = 45+15K₁+15K₂+3K₃+3K₄,
    T = 4(8−w)(10−w)(12−w)       = 66+30K₁+9K₂+3K₃.

The sum of Q equals Q(0) = 45·256, so the positive contributions at
14 and 16 cannot occur. The sum of T then gives
66·256 = 3840+192 A(6), hence A(6)=68.

Now extend a [17,9] code of distance at least 5 by overall parity.
The even [18,9] code has distance at least 6. A word of weight 14 or
16 could be retained by shortening at one of its zero positions and
choosing eight dimensions through it, contradicting the preceding
paragraph. At length 18 the same Q is 45+15K₂+3K₄. Its sum is at least
45·512, and only weights 0 and 18 can contribute, each with 45·256.
Thus the extension contains the all-ones word. Puncturing gives the
all-ones word in length 17, and shortening the parity position gives
at least 68 original words of weight 6.

### Excluding 14 and 18 in the even case

Suppose an even [31,10] code of distance at least 12 has a word x of
weight 14. Its residual has the parameters just considered. The 68 or
more words of weight 6 lift to distinct pairs of weights 12 and 14.
For **every** word x of weight 14 the residual all-ones word lifts to
a pair y, y+x whose weights sum to 48 and whose zero sets are disjoint.

At most seven such words x can arise from pairs of weights 24 and 24.
Indeed the p zero sets of the words of weight 24 have size seven and
meet pairwise in at most one position. If r_i is the multiplicity of
position i, the number of disjoint unordered pairs is

    p(p−1)/2 − Σ_i r_i(r_i−1)/2 ≤ 3p − 9p²/31 ≤ 31/4.

Here Σ_i r_i = 7p and 31 Σ_i r_i² ≥ 49p². Each pair determines x.

There must therefore be a word a of weight b ≥ 26. It is unique, since
the weights of any two distinct words sum to at most 50 by the distance
condition. Put B equal to its zero set, H equal to the subcode vanishing
on B and h = dim H ≥ b−21. Apart from pairs of weights 24 and 24, each
lifting pair above must contain a. Its sum x is one on every position
of B. If b ≥ 28 there is no word of weight 24 at all.

* When b = 26, addition of a pairs the words of H other than 0 and a
  into weights 12 and 14. This gives at least 15 words of weight 14
  vanishing on B, more than the seven possible exceptions.
* When b = 30 or 28, H has no words of weight 14. On the support of a
  the mean square of the sign sum on H is an integer at least b. It
  counts ordered pairs of positions that agree on H, including pairs
  of identical indices. On a translate of H this mean cannot increase,
  since each surviving pair now contributes 1 or −1.
  For b = 30 the nontrivial pairs in H have weights 12 and 18. The
  mean is 36+1728/2^h, not integral for h ≥ 9. For b = 28 the weights
  are 12 and 16, giving 16+1536/2^h. Hence h = 7 and the mean is 28.
  Projection onto B has rank three. Take the coset with exactly one
  specified 1 on B. Each pair there has weight sum 30, and neither word
  can have weight 14 because it misses two positions of B. The weights
  are 12 and 18. Their restrictions have weights 11 and 17, so the
  mean square is 36, a contradiction.

A word of weight 18 would now have a [13,9] residual of distance at
least 3. Its even subcode has dimension at least eight and contains a
word of weight 4, by the length-13 obstruction above. Its lifts have
weight sum 26, forcing a word of weight 14.

Finally at length 31 take

    4(12−w)(16−w)(20−w) = 15+15K₁+3K₂+3K₃.

The sum is at least 15·1024, the contribution at zero alone. The
polynomial is nonpositive at every remaining allowed nonzero even
weight. Thus all nonzero words have weights in {12,16,20}.

### Removing the parity hypothesis

Delete any position and append overall parity. The dimension is
unchanged, and the new distance is at least 12. An odd weight w below
31 can be changed in this way to both w−1 and w+1 by choosing different
positions. No two allowed weights differ by two. Weight 31 would
become 30. This proves the desired assertion in full generality.

## Shortening, extension and counting

We use three results proved in the included length-32 library.

1. At distance at least 12 the maximum dimension at length 32 is 11.
   Each such parent of dimension 11 contains the all-ones vector, and
   its only other nonzero weights are 12, 16 and 20. There are two
   parent classes.
2. For each fixed parent the 1,024 complements to the all-ones line
   split into two orbits, with 992 of full support and 32 with one zero
   position. Every ten-dimensional code with nonzero weights in
   {12,16,20} is such a complement in its canonical parent.
3. The one-zero complements have weight counts (310,527,186) and
   automorphism group of order 155.

The parent proof goes through small residual codes, a finite set of
compatible extensions checked in Lean and coordinate permutations on
the two resulting parents. The files from this earlier project are
included, with no dependency on a downloaded table or theorem database.

Adjoining a fixed zero position to a length-31 code preserves dimension
and distance. Dimension 11 is impossible by the all-ones conclusion.
At dimension 10 the weight result proved above lets us add the
all-ones vector after padding, since 32−20 = 12. This produces a parent.
Conversely, shortening at the specified position of any parent reduces
the dimension by one and inverts this construction. Any parent of the
stated parameters containing the padded code must coincide with this
one. These are inverse operations on **labelled** subspaces.

The padded codes have their unique zero at the new position. Equivalence
of padded codes is therefore equivalent to equivalence before padding,
and the parent criterion gives exactly two classes. Erasing the zero
preserves the automorphism group. The above enumerator follows.
The nonzero columns are also distinct, as follows for example from
dual distance five proved below.

There are 31!/155 labelled copies per class and twice as many in total.
An automorphism of order 31 exists by Cauchy's theorem and is a single
cycle. There are exactly 30 such automorphisms. Indeed, let H be a
subgroup of order 31. On the five cosets of H any element of order 31
acts trivially since 31 does not divide 5!. Such an element belongs to H.
All 30 nonidentity elements of H work. For each, choose any of 31
starting positions and follow the cycle. These 930 coordinate orders
are precisely those giving the standard cyclic shift, with each
resulting subspace attained 155 times. We get six per class and twelve
in all. Generator matrices and coordinate orders are not counted as
additional subspaces.

## The last layer at length 31

Suppose y is at distance at least 11 from a length-31 optimum C.
Adjoining (y,1) to the padded code gives a dimension-11 parent of
distance at least 12. Its all-ones word shows that the bitwise
complement of y lies in C. Conversely if y belongs to the all-ones
coset, the distances to C are obtained by subtracting the weights of
C from 31. There are 186, 527, 310 and one codewords at distances
11, 15, 19 and 31, respectively. This proves the radius and gives
exactly 1,024 farthest vectors.

## Dual codes, designs and covering

Let C have length 31 and dimension 10, or length 32 and dimension 11,
with minimum distance at least 12. Take the dual D with respect to
the binary dot product. Let N_j(y) count the words of D at distance j
from a binary word y, and let T be the support of y. Expanding over
all j-subsets and summing the characters of C gives

    |C| N_j(y) = Σ_{x∈C} (−1)^(Σ_{i∈T} x_i) K_j(wt(x)).

Indeed the character indexed by the symmetric difference of T and a
j-subset U contributes exactly when that difference supports a word
of D. For y = 0 this gives the MacWilliams formula. The enumerators
of C have counts (1,310,527,186) at (0,12,16,20) in length 31 and
(1,496,1054,496,1) at (0,12,16,20,32) in length 32. Evaluating the
formula gives every coefficient in the two lists in
`ShortChallenge.lean`, with zero coefficients beyond the length.

At length 31 the dual has 186 words of minimum weight 5.
The combination K₃+K₂+5K₁+5K₀ vanishes on the three nonzero primal
weights and has value 5,120 at zero. Thus at every center

    N₃ + N₂ + 5 N₁ + 5 N₀ = 5.

For a specified pair T the zero word contributes to N₂. The only other
contributions come from words of weight 5 whose supports contain T,
so these supports form a 2-(31,5,4) design.

At length 32 the dual has 992 words of minimum weight 6. For a
specified triple T apply the same argument to K₃+5K₁. Its values at
0 and 32 are 5,120 and −5,120. The all-ones word changes sign in the
character sum, so we obtain N₃+5 N₁ = 5. One of these contributions is
the zero word. This gives a 3-(32,6,4) design. To cover arbitrary
centers use K₄+8K₃+10K₂+40K₁+40K₀, which also vanishes at weight 32
and takes the value 81,920 at zero. Consequently

    N₄ + 8 N₃ + 10 N₂ + 40 N₁ + 40 N₀ = 40.

The two identities for arbitrary centers bound the dual covering
radii by 3 and 4. For sharpness at length 31 choose a triple contained in
no support of weight 5. Such a triple exists since 186·10 < 4,495.
A dual word within distance two of its indicator would have weight 5
and contain that triple, a contradiction. At length 32 there is likewise
a four-set in no support of weight 6, since 992·15 < 35,960. Its
indicator cannot have a dual word within distance two. Distance three
is excluded by evenness of the dual, since the primal contains the
all-ones word. At a farthest center the corresponding identity gives
exactly 5 or 40 nearest dual words, respectively. Both dual codes
correct two errors.

## Reading the Lean statements

All names below are in `ThreeWeight.General`. The independent statements
are in `ShortChallenge.lean` and the solution imports are collected in
`ShortSolution.lean`.

| Topic | Declarations |
|---|---|
| Distance forces the three weights | `Base31.forced` |
| Maximum, equivalence, profile and extension | `Distance31.optimal`, `profile`, `parent_iff`, `unique_extension`, `labelled_bijection` |
| Group and total masses | `Distance31.symmetry`, `cyclic_classes`, `labelled_per_class`, `labelled_count` |
| Fixed shift on the labelled positions | `CyclicMass.per_class`, `all_cyclic` |
| Farthest vectors in length 31 | `Distance31.radius`, `deepest_iff`, `outer_distances`, `farthest_count` |
| Duals | `BinaryDual.macWilliams`, `spectrum31`, `spectrum32`, `dual31`, `dual32` |
| Minimum dual supports | `BinaryDual.design31`, `design32` |
| Hamming metric and dual covering | `BinaryDual.hamming`, `packing31`, `packing32`, `radius31`, `radius32` |

The notation [n,k] refers to binary subspaces of dimension k in n
positions. The quantifier over distance is the lower bound on every
nonzero weight. The code of length 32 in the dual results always has
dimension eleven. All one-zero complements used in the class argument
have dimension ten. The appended zero is a coordinate of a subspace.
The ambient parent also contains words that are nonzero in that position.

## Reproduction

In the directory of this file run `bash reproduce.sh` with Git, elan,
Bash, GNU coreutils and Python 3 available. The first setup needs
network access to fetch dependencies. The script verifies SHA256,
builds with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, replays all 101 solution
modules with leanchecker, elaborates the independent challenge and audits
all 28 theorem roots. The challenge alone has 28 placeholder proofs.
No solution file imports it. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted.

Twenty altered targets must give twenty specific type mismatches. These change weights, dimension, extension, group order, counts of labelled and cyclic codes, farthest vectors, dual incidences, radii and nearest-neighbour counts.
The supplementary tests are in `Negative.txt`. They are excluded
from both import closures. The script does not run Comparator. Use
`comparator.json` with the
[pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
to compare the exports. The local comparison requires the Lean,
con-ron and NanoDa checks. See `VALIDATION.json` for inputs and evidence.

## Earlier results

The two classes, group orders, weight restrictions and several covering
results are known. The contribution here is a checked derivation from
the distance constraint, including the parent classification, plus the
precise counting and covering statements. This package uses the
[earlier length-32 proof](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32) as a self-contained library,
copied without modification. Its 69 modules precede the 32 new ones in
the replay order. The additional sources for the parent calculation and
all links to earlier formalizations are listed in `formalization.yaml`.

* I. Bouyukliev, S. Bouyuklieva, T. A. Gulliver, P. R. J. Östergård, [Classification of Optimal Binary Self-Orthogonal Codes](https://combinatorialpress.com/article/jcmcc/Volume%20059/vol-059-paper%203.pdf). Section 19 reports double evenness in length 31. Table 2 includes the two self-orthogonal classes. Here the weight restriction is deduced from distance before applying any classification.

* D. E. Downie, N. J. A. Sloane, [The Covering Radius of Cyclic Codes of Length up to 31](https://neilsloane.com/doc/Me120.pdf). Table I includes the distance-twelve cyclic codes and their radius. We characterize the entire last layer without requiring cyclic coordinates.

* R. Bienert, B. Klopsch, [Automorphism groups of cyclic codes](https://doi.org/10.1007/s10801-009-0179-y). Table 2 gives the group type in the relevant cyclic parameters. We prove cyclic realizability and count labelled codes.

* T. Baicheva, [Оптимални кодове за контрол на грешки и оптични комуникации](https://www.math.bas.bg/IMIdocs/ZRASRB/docs/Tsonka_Baycheva_dmn/Tsonka_Baycheva_Diss.pdf). Appendix, Table 4.1.1, entries 64 to 66. The last entry has distance ten and is excluded. These polynomials are not input data for the proof.

* J. MacWilliams, [A Theorem on the Distribution of Weights in a Systematic Code](https://doi.org/10.1002/j.1538-7305.1963.tb04003.x). We prove the binary coefficient identity by character sums and use a version at an arbitrary center.

* E. F. Assmus, H. F. Mattson, [New 5-designs](https://doi.org/10.1016/S0021-9800(69)80115-8). The Assmus–Mattson theorem applies to the stated minimum-support designs. Here the incidence numbers are proved directly for each specified set.

* A. R. Calderbank, P. Delsarte, N. J. A. Sloane, [A Strengthening of the Assmus-Mattson Theorem](https://neilsloane.com/doc/Me154.pdf). Theorem 1 records the binary design criterion. No theorem from this paper is imported.

* I. Bouyukliev, E. Jacobsson, [Minimum lengths for codes with given minimal primal and dual distance](https://www.moi.math.bas.bg/oc2009/a4.pdf). Page 23 reports both class counts, both dual distances and the transitive automorphism groups. The solution checks the classifications from first principles.

* J. Rifà, V. Zinoviev, [Cyclic completely regular codes C₁,₅](https://doi.org/10.1007/s10623-026-01860-8). Equation (2) and Theorem 1.4 give related packing and radius results for the two cyclic families at odd extension degree. The comparison here starts with all distance-optimal primal codes.

* V. Chubenko, S. Kurz, [Divisible minimal codes](https://arxiv.org/abs/2312.00885v3). Page 10 gives representatives of both length-31 types obtained here on deleting the zero position.

The Assmus–Mattson criterion also explains the design parameters.
For the duals the numbers of nonzero primal weights at most n−t are
three in both cases. This is d−t with (d,t) equal to (5,2) and (6,3).
The checked proof computes the local incidence numbers directly.

## Attribution

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
DeepSeek Flash suggested an index-swap argument used in the earlier
library. The length-31 distance argument, counting proofs, formalization
and independent agent reviews used OpenAI Codex.

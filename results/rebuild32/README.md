# Reconstructing binary codes of length 32 from their minimum supports

For binary linear codes of length 32, dimension ten and minimum distance at least twelve, assume some position is missed by every word of weight twelve. The twenty code types yield nineteen support systems on all 32 positions. Exactly one admits two inequivalent codes. A single four-point count distinguishes all nineteen. We determine labelled reconstruction numbers, stabilizers and deepest cosets of the span of the minimum words. A character identity gives a recognition test and its sharp boundaries.

The input records all 32 points. There are ten support systems with one labelled reconstruction, eight with two equivalent reconstructions and one with two inequivalent reconstructions. The two base codes and many subcodes are known. We study what can be recovered from the minimum words. We make no claim of priority.

For a separate check of the table and stabilizers run `python3 -IB incidence.py > points.txt` with Python 3.11 or later. With LF endings the expected SHA256 is
`15147378e01369ac7ac616072f61c11cfda424d8f5a10377cacc65d07b9c4332`. This check works directly with the twenty models. The Lean proof does not depend on it.

## Theorems

See [RecoveryChallenge.lean](RecoveryChallenge.lean) and [RecoverySolution.lean](RecoverySolution.lean).
Only the independent challenge uses placeholders.

- Energy, recognition and boundary examples. `ThreeWeight.Recovery.character_test`, `ThreeWeight.Recovery.odd_failure`, `ThreeWeight.Recovery.criterion`, `ThreeWeight.Recovery.recognition`, `ThreeWeight.Recovery.strict_cutoff`, `ThreeWeight.Recovery.strict_distance`
- The span of the minimum words. `ThreeWeight.Recovery.span`, `ThreeWeight.Recovery.dimension`
- Support systems, four-sets and exceptional pair. `ThreeWeight.Recovery.classification`, `ThreeWeight.Recovery.scalar_test`, `ThreeWeight.Recovery.spectrum`, `ThreeWeight.Recovery.realization`, `ThreeWeight.Recovery.inequivalent`
- Labelled fibres, parent counts and masses. `ThreeWeight.Recovery.multiplicity`, `ThreeWeight.Recovery.parent_count`, `ThreeWeight.Recovery.unique_mass`, `ThreeWeight.Recovery.ambiguous_mass`
- Deepest cosets and their leaders. `ThreeWeight.Recovery.span_cover`, `ThreeWeight.Recovery.deep_iff`, `ThreeWeight.Recovery.deep_counts`, `ThreeWeight.Recovery.leaders`, `ThreeWeight.Recovery.all_leaders`, `ThreeWeight.Recovery.zero_case`

## Argument

### 1. What can be recovered?

Let C be a binary linear code of length 32, dimension 10 and minimum
distance at least 12. Suppose that some position is missed by every
word of weight 12. We retain all 32 positions, including the isolated
ones. We allow zero columns and equal columns. No position is marked.

Write L for the set of words of weight 12 and H for its binary span.
Over the binary alphabet we may identify a word with its support.
We call two such systems isomorphic if a permutation of the 32 positions
takes one set of supports onto the other. A labelled reconstruction of L
is a code in this family with exactly those minimum words on the
original positions. Let m be the number of such codes.

There are twenty permutation classes of codes and nineteen isomorphism
classes of support systems. To distinguish the latter, count the
four-subsets contained in **exactly two** members of L. Denote the
result by q. Two systems in the family are isomorphic if and only if
their q values agree. Precisely when q = 10050, L is realized by two
inequivalent codes. Eight other systems have two labelled reconstructions
of the same code type. Each of the remaining ten determines the code
on its original positions.

The hypotheses include the missing position. There is no claim about
recovering arbitrary binary codes of these parameters.

### 2. Recognition from the weight distribution

Let a binary code of length n have dimension k. Regard its columns as
linear forms on the code. Let p count unordered pairs of distinct
positions with equal forms and let h count the columns equal to the sum
of all the columns, the parity form. Define

    E = Σ_{x in C} (n − 2 wt(x) − (−1)^wt(x))².

The first two terms inside the square sum the characters associated
with the columns. Orthogonality, including the trivial character, gives

    E = 2ᵏ (n + 1 + 2p − 2h).

If h is positive, fix one parity position. The h−1 other occurrences
give as many equal pairs with this position. Equality p = h−1 holds
exactly when deleting the chosen occurrence leaves distinct columns.
If h is zero equality is impossible. Thus for even n the following
is a test for both dimension and column structure. For any natural s,

    E = (n−1) 2ˢ

holds precisely when k = s and one can delete a parity position to
obtain distinct columns. Indeed both coefficients of the powers of
two are odd, so the powers agree. At odd length 5 the repetition code
and the two-dimensional code (a,a,b,b,a+b) have full support and the
same energy 32.

Now take n = 32. Puncturing at a missed position preserves dimension
and the lower distance bound. The length-31 classification in the
proof library gives distinct nonzero columns and weights 12, 16, 20
with counts 310, 527, 186, respectively. The deleted position is
therefore a parity position. Conversely a parity position vanishes on
every word of weight 12. In particular the entire family is recognized
by minimum distance at least 12 and E = 31744, even without specifying
the dimension separately.

At dimension ten and distance at least 12, the following are equivalent
to membership in the family.

- E < 33792. This follows from the spacing 2 · 1024 in the energy identity.
- A₁₂ + A₁₃ = 310, A₁₆ + A₁₇ = 527 and A₂₀ + A₂₁ = 186,
  where Aⱼ counts words of weight j. The forward implication follows
  by puncturing. Conversely the counts account for all 1023 nonzero
  words. The squared terms coincide within each pair of weights and
  give E = 31² + 310 · 7² + 527 + 186 · 9² = 31744.

Both boundaries matter. A projective dimension-ten example with
nonzero weights 12, 16, 20 has p = h = 0 and E = 33792. Its pair sums
are distinct by the length-32 theorem proved in the library. Split a
weight-12 support into two six-sets. The 36 cross sums cannot all be
columns. Replace one column of such a pair by its sum with the other.
This invertible coordinate shear keeps the code projective, changes
any weight by at most one and drops this weight from 12 to 11. The
unchanged member of the pair is the new parity column, so E = 31744.
Neither boundary example belongs to the family.

### 3. The span of the minimum words

Fix a missed position i and clear it. Write D for the cleared code
with a zero in position i. The operation is injective on C and recovers
the punctured code with zero padding. We can write C as the set of
vectors x + f(x)eᵢ for x in D and a linear form f on D. Its even part
consists of the vectors in the kernel of f. The minimum words are
exactly the weight-12 words of D killed by f.

For a form g on D, let b(g) be the sum of (−1)^g(x) on the weight-12
words of D. Here b(0) = 310. The slice counts of the base codes give
−10 ≤ b(g) ≤ 70 for every nonzero g. If g kills the minimum words of C,
then summing the character identity on the slice f(x) = 0 gives

    b(0) + b(f) = b(g) + b(g+f).

The left side is at least 300. If both forms on the right are nonzero
the right side is at most 140. Thus the annihilator of L in the dual
of D is exactly the span of f, including when f = 0. Consequently H
is the even part of C. Its dimension is ten when C has a zero column
and nine otherwise. This identifies the subspace to be extended using
only the minimum supports.

### 4. Labelled reconstructions and parents

Put K = H + ⟨1⟩, where 1 denotes the all-one word. It is outside H
because of the missed position. On the fixed positions, the map

    C ↦ V = D + ⟨1⟩

gives a bijection from the reconstructions of L to the dimension-eleven
codes of minimum distance at least 12 containing K. Indeed D has no
nonzero weights outside 12, 16, 20, so V has the required distance.
Conversely take such a V and put D′ = {v in V | vᵢ = 0}. This space
has dimension ten and intersects K in H. Take the words of H unchanged
and add eᵢ to the words of D′ outside H. This is linear since H has
codimension zero or one in D′. Each new word outside H has weight at
least 13, while the weight-12 words in H are exactly L. Clearing i
and adjoining 1 recovers V. Applying the inverse to the original V
returns C since its parity at i distinguishes the two parts.

If H has dimension ten, K already has dimension eleven and m = 1.
Otherwise K is a hyperplane in any parent. The parent-intersection
theorem proved in the library implies that at most two parents contain
this hyperplane. If they are distinct and equivalent, they differ
by a transposition. Their common hyperplane is fixed pointwise by
that transposition. Indeed equality on the two positions cuts out a
hyperplane of the first parent which lies in the intersection. In the
other direction, a repeated pair of columns in K gives a transposition
fixing K and moving any parent to a distinct parent.

A repetition in K is equivalent to a repetition in C or a relation
among three distinct columns of C with sum zero. To see the forward
implication, two equal columns on H have difference zero or the
parity form on C. In the latter case, in the absence of a repetition,
they give a triple with i. The zero-column case has H = C. Conversely
a repeated pair remains equal on K. Any triple must involve i, since
the remaining columns have no such relation. Its other two positions
are equal on H and hence on K. This explains the equivalent-parent
ambiguity. To distinguish it from ambiguity across two inequivalent
codes we next identify the support systems themselves.

### 5. The four-point test

Use the field of 32 elements with polynomial X⁵ + X² + 1. Integers from
0 to 31 encode coefficients in the polynomial basis, constant term
first. The two base types have columns (x,xᵉ) at nonzero x for e = 3, 5.
Put the extra column at x = 0. Multiplication by a nonzero scalar on x
and squaring generate the base permutation group of order 155. The
resulting action on columns (a,b) is generated by

    (a,b) ↦ (ua,uᵉb),    (a,b) ↦ (a²,b²).

There are ten orbits for each e. If a is nonzero, set it to one and
take a squaring orbit of b/aᵉ. If a = 0 only the distinction between
zero and nonzero b remains. The classification of codes with a missed
position in the proof library verifies completeness and inequivalence
even if an equivalence moves the missed position. In the table g is
the order of the code automorphism group and s is the order of the
support-system automorphism group. Each acts on all 32 points. Of the
tabulated statistics only q varies with e for a fixed tag.

| tag | extra column | size of L | q for e = 3 | q for e = 5 | m | g | s |
| ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | (0,0) | 310 | 155 | 310 | 1 | 155 | 155 |
| 1 | (1,0) | 150 | 10240 | 10615 | 1 | 5 | 5 |
| 2 | (0,1) | 150 | 10050 | 10050 | 2 | 5 | 5 |
| 3 | (1,1) | 190 | 4285 | 4655 | 2 | 10 | 20 |
| 4 | (1,2) | 150 | 10114 | 10474 | 1 | 1 | 1 |
| 5 | (1,3) | 158 | 9493 | 9430 | 2 | 1 | 2 |
| 6 | (1,6) | 150 | 10289 | 10277 | 1 | 1 | 1 |
| 7 | (1,7) | 158 | 9417 | 9356 | 2 | 1 | 2 |
| 8 | (1,8) | 158 | 9451 | 9398 | 2 | 1 | 2 |
| 9 | (1,9) | 150 | 10264 | 10311 | 1 | 1 | 1 |

For an explicit computation of q, enumerate all binary combinations of
the ten rows and retain those of weight 12. For each position form the
set of indices of retained words containing it. For each unordered
four-set intersect the four sets and count one when the intersection
has size two. This is invariant under all coordinate permutations.
The Lean computation packs sets of indices into bits. It proves that
the 1024 indices enumerate the code bijectively, that the incidence bits
match membership and that the recursion with and without the last point
counts each four-set once. Cardinality two is tested by deleting a set
bit and checking for a singleton, excluding zero. The checks for the
twenty representatives are imported by Rebuild32Four.

Only tag 2 gives a repeated q value. In this case the pullback of the
cubic model along the following permutation agrees with the quintic
model on the even parts.

    0  1 31 30 18 19 13 12 24 25  7  6 10 11 21 20
    9  8 22 23 27 26  4  5 17 16 14 15  3  2 28 29

Indeed in each model only row 5, numbering from zero, is nonzero at
the inserted point. The images of the ten rows, with row 5 replaced
by zero, have the following row-combination masks in the target model,
with bit j indicating row j.

    19 6 2 26 14 0 398 656 322 842

This gives inclusion and the two spaces both have dimension nine.
The inverse masks are checked as well in Rebuild32Across. The codes
themselves have different base types. This proves the nineteen-class
claim and identifies the only ambiguity up to permutation. In Lean,
Rebuild32Across proves existence. The converse in Rebuild32Diagram
does not require the q table. It reduces a pair with the same minimum
words and different base types to the displayed pair by matching
the missed positions on ordered edges between inequivalent parents.

### 6. Fibres, masses and distances

If two distinct labelled reconstructions are equivalent, their parents
at the same missed position are equivalent. An equivalence can be made
to match the chosen positions by swapping equal parity columns. The
parent argument of Section 4 now forces a repetition in K. A repeated
column in C occurs precisely at tag 3 and a triple precisely at tags
5, 7 and 8. Each yields a second reconstruction by switching the
parent. Tag 2 has the alternative just exhibited. This proves the
column m in the table. In particular the criterion for m = 2 is the
presence of a repeated column, a triple or q = 10050.

The stabilizer of C inside the permutation group of L has order g.
Its index counts reconstructions equivalent to C, since any permutation
carrying C to another code with minimum words L must preserve L. This
index is two at tags 3, 5, 7 and 8 and one elsewhere, including tag 2.
This gives s. In Rebuild32Designs the proof uses Mark32.mass to count labelled
codes for each fibre size. The identity fibres relates this count
to the number of systems times that fibre size. Equivalently, sum
32!/s once per distinct q within each group. There are

    994 · 32! / 155    labelled systems with one reconstruction,
    1023 · 32! / 310   labelled systems with two reconstructions.

The denominator 310 is applied after summing the rational contributions.
Counting the codes with multiplicity gives 2017 · 32! / 155.

Finally suppose H has dimension nine. A coset y+H at distance at least
13 defines the reconstruction H + ⟨y⟩, since it adds no new word of
weight 12 or less. Conversely a reconstruction consists of H and one
such coset. Its number of weight-13 words is 310 − |L| by Section 2.
This is positive, so the radius of H is exactly 13. Its deepest cosets
are in bijection with the m reconstructions, accounting for 512m words
at distance 13. In each such coset the number of leaders is 120 in the
repeated-column case, 152 in the triple case and 160 otherwise. Across
all deepest cosets this gives m times A₁₃ leaders.

When there is a zero column, H equals C. Apply the radius bound of
Bisect32 and the count of deepest cosets of Deep32 to this padded
code. Its radius is 12 and the all-one coset is the unique deepest
coset, of size 1024. Equivalently, the base code on the other 31
positions has radius 11 and a unique deepest coset. Indeed the
distance to the padded code is the distance after puncturing plus
the bit at the zero position.

The radius computations in this section concern the span H. When
there is no zero column the original ten-dimensional code has a
different radius.

## Reproduction

Run `bash reproduce.sh` in this directory with Git, elan, Bash, GNU
coreutils and Python 3. Fetching pinned dependencies needs network
access on the first run. The script checks SHA256, builds with
Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`, replays
219 solution modules using leanchecker, elaborates the challenge,
audits 23 roots and checks 23 deliberate type errors from
`Negative.txt`. The independent challenge is outside the solution import
graph. The solution uses only propext, Classical.choice and Quot.sound.

For a separate comparison use the
[pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
with `comparator.json`. The reproduction script itself does not run
Comparator. See `VALIDATION.json` for the local comparison record,
which distinguishes earlier identical builds from fresh compilation.
The comparison included con-ron, NanoDa and the Lean kernel.

## Sources and attribution

- [Classification of Optimal Binary Self-Orthogonal Codes](https://combinatorialpress.com/article/jcmcc/Volume%20059/vol-059-paper%203.pdf) — Section 19 reports double evenness in length 31. Table 2 includes the two self-orthogonal classes. Here the weight restriction is deduced from distance before applying any classification.
- [Minimum lengths for codes with given minimal primal and dual distance](https://www.moi.math.bas.bg/oc2009/a4.pdf) — Page 23 lists both length-31 base types and both dimension-eleven parents. The formal dependency contains the classifications used here.
- [The Covering Radius of Cyclic Codes of Length up to 31](https://neilsloane.com/doc/Me120.pdf) — Table I includes the two cyclic length-31 base codes of radius eleven. We also count deepest cosets for the spans of the minimum supports.
- [Automorphism groups of cyclic codes](https://doi.org/10.1007/s10801-009-0179-y) — Table 2 relates to the coordinate groups of the base codes. The present stabilizers act on the 32-point support systems.
- [Divisible minimal codes](https://arxiv.org/abs/2312.00885v3) — Page 10 lists representatives for the two bases, their frequencies and their common automorphism order.
- [Optimal Subcodes of Self-Dual Codes and Their Optimum Distance Profiles](https://arxiv.org/abs/1203.1527v4) — Section 5.4 constructs a pair of inequivalent parents meeting in dimension ten. We recover labelled codes using parents of an extension of the even subcode.
- [New Extremal Ternary Self-Dual Codes](https://ajc.maths.uq.edu.au/download/17/ocr-ajc-v17-p133.pdf) — Pages 136–137 use extrema of four-point incidences. Here a single frequency suffices for a specific binary family.
- [Shortened Linear Codes From APN and PN Functions](https://doi.org/10.1109/TIT.2022.3145519) — See Theorem 16 and Examples 17–18 for shortened codes. We retain isolated positions and consider reconstruction from the supports.
- [Optimal Linear Codes and Their Hulls](https://doi.org/10.3390/math13152491) — See Tables A7 and A8 for earlier counts. The nine-dimensional spans here have effective length 30 or 31.
- [Optimal linear codes and their hulls (matrix data, version 1)](https://zenodo.org/records/15771416) — Codes of effective length 31 can be matched to entries of the public table. No archived matrix is distributed or used as a proof input.
- [Reconstructing Extended Perfect Binary One-Error-Correcting Codes from Their Minimum Distance Graphs](https://arxiv.org/abs/0810.5633) — A different reconstruction problem involving a minimum distance graph. Here the input is an incidence system on a fixed set of coordinates.

See `formalization.yaml` for the relationship to each earlier formalization.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed. The earlier assistance included an index-swap argument
from DeepSeek Flash in the shared library and earlier checks by MiMo.
Separate Codex sessions contributed the independent agent reviews.

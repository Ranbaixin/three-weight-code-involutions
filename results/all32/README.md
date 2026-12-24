# Four equivalence classes of extremal binary three-weight codes of length 32

## Scope and conclusions

A code here is a binary linear subspace of the space of **all 32 positions**.
Every nonzero word must have weight 12, 16 or 20. We impose no symmetry,
column restriction, or prior requirement that each weight occur. Equivalence
is a permutation of all positions. Elementary row operations preserve the code.

The maximum dimension is 10. At equality there are exactly four classes.
Two have full support and two have a single zero position. The full-support
classes are projective. In every class all three weights occur. The table
counts actual subspaces inside **one fixed** eleven-dimensional parent
before passage to equivalence.

| Zero positions | A12 | A16 | A20 | Complements in each parent | Classes over both parents |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 246 | 527 | 250 | 992 | 2 |
| 1 | 310 | 527 | 186 | 32 | 2 |

Write D for the extension of C by the all-ones line. Together, the coordinate
equivalence class of D and the number of zero positions of C form a
complete invariant. The spectrum by itself cannot distinguish the two classes
in either row. The classification covers precisely the ten-dimensional codes
with this weight restriction. A minimum-distance condition alone admits
additional binary [32,10,12] codes.

## A proof from first principles

### Equality, extension and counting

For a binary linear code of length n and size N let F(x) = n − 2 wt(x).
Write r(x) for the sum of the characters given by unordered pairs of
distinct coordinates. Then F² = n + 2r. Assume F² is 0 or 2n for every
nonzero word. Then 4r² = n² for each such word. Let m(v) count the
unordered pairs giving functional v. Orthogonality gives

    N Σ m(v)² = binom(n,2)² + (N−1) n²/4.

Since Σ m(v)² ≥ Σ m(v) = binom(n,2), for n > 2 this gives N ≤ n².
Equality means precisely that all the pair sums are distinct. At n = 32
this bounds the dimension by ten. An explicit code attains the bound.
Two identical columns at equality would collide after forming pairs
with the same third position. In particular z, the number of zero positions,
is zero or one. Summing F and F² gives A12 − A20 = 128z − 4 and
A12 + A20 = 496, hence the two rows of the table.

The all-ones word is absent from C. Adjoining it produces a space D
of dimension 11 with weights 0, 12, 16, 20, 32, the last weight occurring
once. The frequencies in that order are 1, 496, 1054, 496, 1.
Conversely, for any such D, a coordinate kernel is a complement to the
all-ones line. Fix one complement U. Every other complement is the graph
of a unique linear map from U to that line. This counts 2¹⁰ = 1024
subspaces. Exactly 32 maps give a zero position, since the coordinate
functionals on U are distinct. Every other complement has full support.
This count includes U itself.

### Two blocks of six

Take a word of weight 12 with support A and write B for its 20-position
complement. The code D is doubly even and therefore self-orthogonal.
Every nonempty parity check has size at least six. Indeed the all-ones
word forces even size, and the distinct columns and pair sums exclude two
and four. These distinctness properties on C persist on D.

A is itself a check. Any eleven of its coordinates, regarded as forms on D,
all vanish on the nonzero indicator of B. They are linearly dependent.
Thus A contains a nonempty proper check P and its complement Q in A is
another nonempty check. Both must have size six. A word of D vanishing
on A is zero or the indicator of B, since otherwise it and its complement
on B would have total weight 20 and each have weight at least 12.
Reading five positions in each block and a fixed final position of B is
therefore a linear bijection from D to eleven bits.

Choose a pivot in each six-set. Lift each pair of a nonpivot and the pivot
to a word on all 32 positions. There are five rows per block. Their tails
on B can be complemented individually. Together with the indicator of B
these ten rows generate D.

### Normalization of the first block

The first five rows on B have 20 distinct columns p_j in five bits.
If p_j = p_k for j ≠ k, the sum of the evaluations at these positions is
a sum of evaluations on some subset S of Q. The complement of S in Q
works too. This would give checks of sizes 2 + |S| and 8 − |S|, both at
least six, which is impossible.

Identify the 32 characters on five bits with even subsets of P by adding
the parity bit. A two-set has a tail of weight 10, since the tail and
its complement must both give allowed words. A four-set similarly has
tail weight 8 or 12. The 15 two-set character sums are zero, the 15
four-set sums are ±4, and the constant sum is 20. Parseval gives total
square sum 32 · 20, leaving zero for the six-set character.

Translate to omit the zero column. Fourier inversion there shows exactly
five four-sets have positive sum. Join the two missing vertices of each
such set by an edge on P. At a singleton, inversion gives 16 times its
degree, which must be 0 or 32. Hence the graph is a five-cycle and an
isolated vertex. This determines the first projection up to permuting P
(including the pivot), translating its columns, and reordering B.
All these operations are realized by the chosen frame and changes of lifts.

### Coverage and reconstruction

Fix the first projection. Encode a tail by a nonnegative integer with
position j of B at bit j. Orient each second-block row to have bit 19 zero.
Each row and each pairwise XOR has weight ten. XOR with any first-block
two-set tail or the first-block six-set tail must give weight eight or
twelve. The six-set mask is 1047552. Summing the five second rows gives
mask 1023 by comparing the two blocks with the all-ones word and checking
bit 19.

The row table is proved to cover every possible input. Splitting a mask
after ten bits gives halves of weights four and six in either order.
For five masks, if the two component distances u,v obey u+v ∈ {8,12},
then floor(u/2) and floor((12−v)/2) have the same parity. These necessary
bits select buckets whose coverage is checked. Further exact tests leave
1120 candidates. Relabelings preserving the first projection, together
with a possible flip of each new tail, reduce the first row to a list of
14 representatives. Sort the four remaining rows b < c < d < e. Their
order relative to the first row a is immaterial.

Three residue tables only overapproximate membership. For each a,b we
retain candidates c using the tests for b XOR c and for
1023 XOR a XOR b XOR c, the latter being d XOR e. The same argument
applies after permuting the remaining three positions. Test c < d and
recover e from the total. Every valid tuple belongs to the resulting
twelve-entry table. Lean proves the coverage implications, including those
for all pruning steps. For each entry an explicit bijection of 32 positions
and the images of the generator rows prove inclusion in the corresponding
row space. Equal dimension gives equality.

### Separation and the two orbits in each parent

The two explicit parents have columns (1,x,x³) and (1,x,x⁵), respectively,
using coefficient vectors modulo X⁵ + X² + 1. The proof works directly
with the binary matrices. Each admits a permutation R that cycles the
31 nonzero points. Suppose a coordinate equivalence exists. In the first
automorphism group the two cyclic subgroups of order 31, one transported
by the equivalence, can be aligned. Indeed 31² does not divide 32!, so
the action of one subgroup on cosets of the other has a fixed point.
Composing with a power of R also fixes 1. The equivalence must now multiply
exponents modulo 31 by a nonzero residue. None of the 30 multipliers
transports a particular six-position parity check correctly.

Within a fixed parent, a complement is obtained by adding a ten-bit
parameter to every column (x,xᵉ). Five translations clear the first five
bits of the parameter. A cyclic permutation acts transitively on the 31
nonzero high parts. Hence at most two orbits remain. The parameters zero
and a single high bit have different numbers of zero positions. Both
occur, giving exactly two orbits. Equivalence of complements preserves
the all-ones line and hence induces equivalence of their parents.
Combining these facts proves existence, separation and exhaustion for four
representatives, with a unique representative index for every input code.

## Why the distance hypothesis alone suffices for the parents

An eleven-dimensional binary code D of length 32 and minimum distance
at least 12 necessarily contains the all-ones word. Its remaining nonzero
weights belong to {12,16,20}. This assertion is proved separately from
the classification under a weight restriction.

### Residual codes

Suppose a binary code of dimension k+1 and distance at least d has a word x
of weight w with 0 < w < 2d. Restrict to the coordinates where x is zero.
The kernel consists of 0 and x. Any further kernel word and its sum with
x would be disjoint and have total weight w < 2d. The residual has
dimension k. The two lifts of any nonzero residual word z have weights
with sum w + 2 wt(z). Consequently wt(z) ≥ d − floor(w/2).

### The obstruction in length 19

A binary [19,10] code of distance at least six would give an **even**
one with the same lower bound. Puncture one position, retaining dimension
ten and distance at least five, then append a parity coordinate.

In such an even code consider the sums of the coordinate functionals over
the 171 pairs and 969 triples of positions. There are only 1024 linear
functionals. Two distinct subsets have equal sum. Take their union, extend
it to a set S of six positions and choose i in their symmetric difference.
Any word zero on the five positions in S other than i also vanishes at i.
The subspace of these words has dimension at least five. Deleting S
preserves weight, so it suffices to exclude an even [13,5] code of
minimum distance at least six. The argument needs a dependence supported
inside S. It does not assume that S itself is a parity check.

Write F = 13 − 2w at weight w. With Kᵢ the sum of products of i signs
on different coordinates, F² + 2F = 13 + 2K₁ + 2K₂. Summing any Kᵢ
over a binary linear code gives a nonnegative number, by character
orthogonality, including in the presence of repeated or zero columns.
The sum of F² + 2F is therefore at least 13 · 32 = 416. Weight ten is
impossible by the residual argument, which would give dimension four on
three coordinates. At most one word has weight twelve, since two distinct
such words would have distance two. The polynomial is 195 at zero, 3 at
six and eight, and 99 at twelve. The upper bound 195 + 31 · 3 + 96 = 384
contradicts 416.

Thus dimension is at most nine in length 19 at distance at least six,
by passing to a ten-dimensional subspace if necessary. Nine rows attaining
the bound are given in `Example19.lean`. Their integer masks, with the
low bit first, are 255, 1628, 2387, 13095, 20569, 37709, 70211, 135729,
266614. The encoder proof checks every input, its rank, and exact distance.

### Gaps and equality in length 32

A word of weight 13 or 14 in D would give a residual of dimension ten
in length 19 or 18 and distance at least six or five, respectively.
In the second case a parity bit again gives the impossible code in
length 19. A word of weight 19 would give a [13,10] code of distance
at least three. Two of the thirteen unit vectors are in the same one
of its eight cosets, a contradiction.

Weights 17 and 18 give residual lengths 15 and 14 respectively. In each
case the two-element subsets outnumber the cosets of the residual code
(105 > 32 or 91 > 16). Two incidence vectors differ by a nonzero even
word of weight at most four. The residual distance is at least three,
so this weight is four. Its lifts have total weight 25 or 26, forcing
one to have weight 13 or 14. Both have already been excluded.

For F = 32 − 2w the expansion

    F(F + 32)(F² − 64) = 960 + 960K₁ + 240K₂ + 192K₃ + 24K₄

gives an aggregate lower bound of 960 · 2048. The zero word alone
contributes exactly this amount. The gaps at 17, 18 and 19 make every
remaining contribution nonpositive, hence each is zero. The possible
positive weights are 12, 16, 20 and 32. Weight 32 must occur, since
otherwise the three-weight bound would give dimension at most ten.
This proves the required membership of the all-ones word.

Finally, dimension greater than eleven would yield an eleven-dimensional
subspace vanishing on a fixed position, contradicting that membership.
The two parents have 496 words of weight twelve each and exhaust the
ordinary optimal codes as well. The distance-only argument applies at
dimension **eleven**. At dimension ten, deleting the last generator row
of the exponent-three parent in `Sep32Defs.lean`, while keeping the
all-ones row, gives a counterexample to dropping the weight restriction.

The numerical bounds in lengths [19](https://www.codetables.de/BKLC/BKLC.php?q=2&n=19&k=10)
and [13](https://www.codetables.de/BKLC/BKLC.php?q=2&n=13&k=5) are known.
In length 19 the tables refer to shortening by a dual dependence
(Construction B). No table entry is a premise of the formal argument.

## Symmetries and the labelled classification

Both eleven-dimensional parents have coordinate automorphism group of
order **4960**. In the given common coordinate labelling their groups
are equal even though the codes are inequivalent. This stronger statement
does not follow from equality of the orders alone.

### The stabilizer of a pair

Fix the unordered pair {0,1}. On the remaining 30 coordinates, join i and j
when i and j are distinct and, as linear functionals on the code, the sum
of the four coordinates 0,1,i,j equals the sum of some pair a,b. Equivalently
the indicated relation holds on the eleven generator rows. No pair of
distinct columns has zero sum and no two unordered pairs of distinct columns
have the same sum. Thus each edge is the completion of {0,1,i,j} to a
six-position check. Only the relation on linear functionals is needed
for invariance.

Use N(i) for the neighbor set, setting N(0) and N(1) empty. Define

    L(i,j) = Σ_{k in N(j)} |N(i) ∩ N(k)|².

Every code automorphism stabilizing {0,1} preserves L. Here is a small
certificate for the upper bound. A superscript in parentheses denotes
multiplicity, restricted to vertices 2 through 31 in the second column.
The last column counts positions with unique entries in the row L(2,·).

| Parent | Diagonal of L | L(2,2) | Unique entries |
| --- | --- | ---: | ---: |
| D₃ | 232 (10), 280 (10), 312 (10) | 280 | 22 |
| D₅ | 272 (10), 276 (20) | 272 | 24 |

The distinguished vertex 2 has at most ten possible images. If it is fixed,
at least 21 coordinates are fixed individually. Each codeword differs from
its image in at most 11 positions. Minimum distance twelve implies that
each codeword is fixed, and distinct columns force the identity permutation.
Consequently at most ten automorphisms send {0,1} to any prescribed pair.

The check in `Aut32Graph.lean` packs the eleven column bits and verifies
all possible pair sums against a bit mask. For an edge it verifies concrete
endpoints a,b. For a nonedge on distinct admissible vertices it verifies
absence from a mask known to contain every pair sum. The tables in
`Aut32Table3.lean` and `Aut32Table5.lean` also check the score data
and the singleton tests. The generating program is immaterial to the
validity of this finite certificate.

### Matching lower bound and common group

In the polynomial coordinates consider the permutations x ↦ Xx, x ↦ x+1
and x ↦ x², denoted R, T and F. The proof checks the permutation tables and
their actions on every row. The powers of R fix zero and are transitive
on the nonzero positions. Together with T this gives transitivity on ordered
pairs of distinct positions. The powers F⁰,…,F⁴ fix 0 and 1 and send 2 to
2, 4, 16, 13, 27 respectively. Applying T to those images gives the five
other images of 2 at fixed unordered pair. Thus the setwise stabilizer has
order ten, giving binom(32,2) · 10 = 4960 for each group.

One can also choose a **common** element zₐ sending 0 to each a. The
32 · 31 · 5 products zₐ Rʲ Fᵘ are distinct. Read the image of 0, cancel
zₐ, read the image of 1, cancel Rʲ, then read the image of 2.
These elements exhaust both groups in the same labelling. No theorem
about automorphism groups of BCH codes is required.

### Counts with fixed labels

A permutation carrying one complement of the all-ones line in D to
another in D preserves D, since it fixes the all-ones word. For fixed parent D
and complement C, automorphisms of D giving any one image of C form a
set of size |Aut(C)|. The proved orbit sizes therefore give
4960/992 = 5 for full support and 4960/32 = 155 for one zero position.

| Family of subspaces on the same 32 positions | Classes | Group order | Number of subspaces |
| --- | ---: | ---: | ---: |
| Dimension 11, minimum distance at least 12 | 2 | 4960 | 2 · 32! / 4960 |
| Dimension 10, three allowed weights, no zero position | 2 | 5 | 2 · 32! / 5 |
| Dimension 10, three allowed weights, one zero position | 2 | 155 | 2 · 32! / 155 |

The labelled identities in Lean are multiplied through by the stabilizer
orders, with no truncating division. They count linear subspaces. Changing a basis leaves the count
unchanged. The maps use an arbitrary transporter for
each target to identify its entire permutation fiber with the appropriate
stabilizer. A consistency check is that the sum of the last two counts
equals 1024 times the first, since every complement has a unique parent.

## Earlier results and scope of this formalization

Both parents, their group orders and examples in every one of the four
classes have precedents. We present a self-contained Lean proof, including
exhaustion, complement counts and the action on each family. The proof does
not rely on the classifications or search code in the references.

The [earlier central-weight development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/44b33d1e9b5230174a4e00707aad2cefb03b4ff1/results/central-moments) already supplies
a numerical dimension obstruction. The files `CodeSpec`, `Moments`,
`Universal` and `Cubic` are shared. See `formalization.yaml` for the
earlier versions and related formalizations. The numerical comparisons
to published matrices below provide context outside the Lean proof.

An [earlier dimension transfer](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a66dafd2b0005ef0cb0522b60a2de4c78d5ffb5c/results/transfer) and its [original source](https://github.com/Ranbaixin/three-weight-code-involutions/blob/ca3007332d65a8ca0196421b19ac6a4f57dc2481/ComplementTransfer.lean)
contain the same Lean proof. Setting n = 32, d = 12 and q = 4 in
`AdjoinOnes.dimension_iff` gives an existence equivalence. The lower
side allows multiples of four in [12,20]. The upper side assumes the
all-ones word, divisibility by four and minimum distance at least 12.
Every proper nonzero word on that side also has weight at most 20 by
complementation. This is precisely the pair of weight conditions here.
The argument below the level of existence matters for classification.
We reason about every complement in a specified parent, prove the orbit
sizes and separate the two parents. At dimension eleven we also deduce
the upper weight condition from minimum distance alone. The solution
does not import that earlier formalization.

### Earlier classifications

1. D. B. Jaffe, [*Optimal binary linear codes of length ≤ 30*](https://doi.org/10.1016/S0012-365X(99)00135-1), Discrete Mathematics 223(1–3), 135–155 (2000). The [publisher abstract](https://www.sciencedirect.com/science/article/pii/S0012365X99001351) explicitly reports two binary `[32,11,12]` codes despite the title. The abstract and [bibliographic record](https://dblp.dagstuhl.de/rec/journals/dm/Jaffe00.html) were checked. The full paper was inaccessible during the audit. No proof detail or theorem number is attributed to it.
2. I. Bouyukliev and E. Jacobsson, [*Minimum lengths for codes with given minimal primal and dual distance*, §3, p. 23](https://www.moi.math.bas.bg/oc2009/a4.pdf#page=4), OC 2009, Varna, pp. 20–25. The last paragraph on p. 23 gives two classes each at `[31,10,12]` and `[32,11,12]`, transitive automorphism groups of orders 155 and 4960 respectively, and the length-32 parent spectrum. Its search starts from 91 length-15 codes. This is direct evidence of the earlier two-parent classification.
3. J. Rifà and V. Zinoviev, [*Cyclic completely regular codes* C₁,₅, Theorem 2.5 and proof, article p. 4](https://link.springer.com/content/pdf/10.1007/s10623-026-01860-8.pdf#page=4), Designs, Codes and Cryptography 94, article 105 (9 May 2026), [DOI](https://doi.org/10.1007/s10623-026-01860-8). For odd m at least 5, the paper separates the cyclic codes with zero pairs `(1,3)` and `(1,5)`. The proof rules out equivalence of their parity extensions by a multiplier argument. At m = 5 the parity-check columns of an extension, including the new position, are `(1,x,x^e)` over the binary field after expanding the last two entries in a basis of the field of order 32. Their row spaces are the two parents D₃ and D₅. Taking duals commutes with coordinate permutations. This gives a precedent for separation. Coverage of every possible parent needs an additional argument.

### Complements and the two spectra

P. Charpin, [*Weight Distributions of Cosets of Two-Error-Correcting Binary BCH Codes, Extended or Not*](https://doi.org/10.1109/18.333859), IEEE Transactions on Information Theory 40(5), 1425–1442 (1994), gives the counts in [§III.C, p. 1435](https://www-rocq.inria.fr/secret/Pascale.Charpin/i3e-char-94.pdf#page=11) and the weight distributions in [Theorem 5(i) and Table V, pp. 1435–1436](https://www-rocq.inria.fr/secret/Pascale.Charpin/i3e-char-94.pdf#page=12). Here is the precise connection.

Let B be the extended binary double-error-correcting BCH code of length 32, and write D for its dual D₃. Sending a coset y+B to the functional x ↦ x · y on D identifies the quotient with the space of linear forms D → 𝔽₂. Odd y gives value 1 on the all-ones word. The corresponding kernel in D is exactly the dual of the union of B and y+B. Every complement arises once in this way, because the field is binary. Minimum coset weight one means precisely that this kernel has a zero position. The reverse implication follows because the functional cutting out that coordinate kernel is unique. Charpin's counts for minimum coset weights one and three become 32 and 992 at m = 5. Table V gives the corresponding nonzero frequencies 310, 527, 186 and 246, 527, 250. The cited theorem concerns weight distributions for this BCH family. Equality of weight distributions alone does not prove transitivity on complements.

A. E. Brouwer, [*The [32,10,12] TFCI code*, pp. 2–3](https://aeb.win.tue.nl/codes/tfci/tfci.pdf#page=3) (19 January 2012), also obtains both three-weight spectra by deleting the last generator in each of two arrays. Both examples match D₅ after adjoining the all-ones word, as confirmed by the coordinate comparisons below. His first array comes from the parity extension of a length-31 code of designed distance 11. Charpin considers a double-error-correcting code of designed distance 5. Taking its parity extension and then the dual gives D₃.

### Earlier matrices for all four classes

For full support, M. Kiermaier, S. Kurz, P. Solé, M. Stoll and A. Wassermann, [*On strongly walk regular graphs, triple sum sets and their codes*](https://doi.org/10.1007/s10623-022-01118-z), Designs, Codes and Cryptography 91, 645–675 (2023), list the frequencies 246, 527, 250 and **at least one** projective type. The column is a lower bound in [arXiv v3, Table 3.1, p. 13](https://arxiv.org/pdf/2012.06160v3#page=13). Their [Appendix A, p. 36](https://arxiv.org/pdf/2012.06160v3#page=36) supplies a generator matrix. Full support is essential in this comparison.

Puncturing a single identically zero position preserves all weights and the dimension. The length-31 code is 4-divisible and minimal. Strict containment of nonzero supports would partition the larger one into two disjoint nonzero supports of total size at least 24, exceeding 20. Thus V. Chubenko and S. Kurz, [*Divisible minimal codes*, §3, p. 10](https://arxiv.org/pdf/2312.00885v3#page=10), arXiv v3 (5 June 2025), apply directly and give both matrices. The authors restate the two-type result in [§4, p. 14](https://arxiv.org/pdf/2312.00885v3#page=14). Appending a zero position is reversible up to permutation. An independent [table by S. Bouyuklieva and M. Dzhumalieva-Stoeva, Appendix A, Table A8](https://www.mdpi.com/2227-7390/13/15/2491), Mathematics 13, article 2491 (2025), also ends with two length-31 codes at dimension 10 and distance 12.

The representative index refers to the concrete definition `Sharp32.rep` in `Four32.lean`. The table records an independent finite computation, separate from the literature's statements. The zero position is numbered starting at one in the source after padding.

| Source matrix | Operation | Parent | Zero position | Representative |
| --- | --- | --- | --- | ---: |
| Kiermaier et al., p. 36, length 32 and dimension 10, weights 12, 16, 20 | Retain all rows | D₃ | none | 0 |
| Chubenko and Kurz, p. 10, left | Append a zero column | D₃ | 32 | 1 |
| Brouwer, p. 3, second | Omit last row | D₅ | none | 2 |
| Chubenko and Kurz, p. 10, right | Append a zero column | D₅ | 32 | 3 |
| Brouwer, p. 3, first | Omit last row | D₅ | 10 | 3 |

Each comparison uses an explicit coordinate permutation to test equality of all 1,024 words in the two subspaces and all 2,048 words in their extensions. Both Lean parent matrices agree bit for bit with the field construction in the polynomial basis modulo X⁵ + X² + 1. Changing a source bit or transposing two image positions failed the equality test in every case. These computations establish the identity of the cited examples with all four representatives. They do not establish exhaustion. The latter is the role of `four_classes`.

### Verifying the five identifications

For each line send source position j to p[j], numbering from zero.
Use the first ten rows of each array on Brouwer's page 3 (BCH-drop,
MS-drop), the length-32 array in the cited Appendix A (KKS), or
the left and right arrays of Chubenko and Kurz with one zero column
appended on the right (CK-left, CK-right). Apply the permutation to
each row. Compare the resulting binary span with the corresponding
representative in `Four32.lean`. Use the last ten rows of `rows3` for
indices 0 and 1 or of `rows5` for indices 2 and 3. For indices 0 and 2
also complement row 5 of these ten rows, counting from zero.
The same permutations work after adjoining the all-ones word.

```text
BCH-drop -> rep 3    16 14 27 23 20 15 18 28 13 0 10 26 30 31 22 29 4 11 19 21 6 25 5 2 24 12 9 1 3 17 7 8
MS-drop -> rep 2    21 19 28 23 22 6 11 5 30 18 12 26 24 29 7 27 8 16 9 0 4 14 31 2 1 20 3 17 25 13 10 15
KKS -> rep 0    13 20 28 5 31 23 21 0 29 19 15 1 30 14 16 25 9 2 7 3 10 17 8 27 24 18 26 12 4 6 22 11
CK-left -> rep 1    2 27 23 25 6 22 28 8 5 7 3 14 4 31 12 20 15 17 21 24 19 11 26 18 1 10 16 9 29 30 13 0
CK-right -> rep 3    17 21 4 10 26 19 22 6 29 23 14 9 27 15 20 25 28 11 16 3 2 30 5 13 12 1 8 18 24 31 7 0
```

### Bounds and related formal work

M. Grassl's tables give binary minimum distance [six for length 19 and dimension nine](https://www.codetables.de/BKLC/BKLC.php?k=9&n=19&q=2) and [five for length 19 and dimension ten](https://www.codetables.de/BKLC/BKLC.php?k=10&n=19&q=2). The latter entry specifically calls for Construction B with at most six coordinates of a dual word. The [length-13, dimension-five bound](https://www.codetables.de/BKLC/BKLC.php?k=5&n=13&q=2) is also five. The pair of [length-32, dimension-eleven](https://www.codetables.de/BKLC/BKLC.php?k=11&n=32&q=2) and [dimension-twelve](https://www.codetables.de/BKLC/BKLC.php?k=12&n=32&q=2) entries already implies the optimum dimension eleven at minimum distance at least twelve.

The general square bound is closely related to classical moment bounds. For binary Krawtchouk polynomials and z = n − 2w, the identity
`z⁴ − 2nz² = 24K₄(w) + 8(n−2)K₂(w) + n(n−2)`
shows how the usual nonnegative moments yield the same bound for these weights. For a binary linear code, vanishing second and fourth dual frequencies is equivalent to distinct sums of coordinate pairs when n > 2. A repeated pair of columns collides after adjoining a common third position, and an equality of disjoint pair sums gives a four-position check. Public Lean developments cover [binary Delsarte inequalities](https://github.com/cslib-community/cslib-frontier/blob/4ddd6bddd85bd2d68e9eca7b7c6779dd1e1fdb65/CslibFrontier/Foundations/Data/Code/Krawtchouk.lean) and [a binary MacWilliams identity](https://github.com/cslib-community/cslib-frontier/blob/4ddd6bddd85bd2d68e9eca7b7c6779dd1e1fdb65/CslibFrontier/Foundations/Data/Code/MacWilliams.lean). Those general results use different interfaces. The inspected declarations do not include the four-class result. They are related work and are not imported by the checked solutions.

### A direct precedent for the common automorphism group

T. P. Berger and P. Charpin, [*The permutation group of affine-invariant extended cyclic codes*, §III.C.1, Proposition 5, p. 2204](https://www-rocq.inria.fr/secret/Pascale.Charpin/Ber-Chari3e96.pdf#page=11), IEEE Transactions on Information Theory 42(6), 2194–2209 (1996), [DOI](https://doi.org/10.1109/18.556607), give an earlier general group theorem. Use their prime p = 2, extension degree m = 5 and λ = 1, 2. The defining set is the union of the binary cyclotomic classes of 1 and e = 1 + 2^λ. No exceptional case applies since 5 is divisible by none of 2, 3 and 4. The authors explicitly include the parity extensions.

The parity checks on the extended code, in the same field labelling in both cases, have columns (1, x, xᵉ) for x in the field of order 32. Thus the duals are D₃ and D₅. A coordinate permutation preserves a subspace if and only if it preserves its orthogonal complement. Hence both parent codes have precisely the same permutation group on this labelling, the maps x ↦ a x^(2^j) + b with a nonzero, b arbitrary and 0 ≤ j < 5. The order is 31 · 32 · 5 = 4960, consistent with the independent classification of [Bouyukliev and Jacobsson, p. 23](https://www.moi.math.bas.bg/oc2009/a4.pdf#page=4).

The consequences for subcodes can be derived directly. Write the columns of a complement as (x + s, xᵉ + t), using arbitrary s and t in the same field. Set y = x + s. As e = 1 + 2^λ, the mixed terms in (y + s)ᵉ are binary linear functions of y. Removing these by row operations leaves (y, yᵉ + u) with u = t + sᵉ. If u is nonzero, scaling the field coordinate by a with aᵉu = 1 gives the representative with u = 1, since e is coprime to 31. The case u = 0 has a zero position. This accounts for the two orbits in a fixed parent. Their sizes are 992 and 32 respectively. Since every automorphism of a complement preserves its extension by the all-ones line, the group orders of the complements are 4960/992 = 5 and 4960/32 = 155.

Given the classification, orbit–stabilizer on all 32 labelled positions also gives twice 32! divided by the corresponding group order for each of the three families (parents, full-support complements, one-zero complements). These consequences follow from prior group and classification results plus the displayed argument. The literature comparison is independent of the formal proof.

## The compared statements

Read `AllChallenge.lean` for the complete statements. A binary code is a
subspace of all binary functions on a finite set of positions, and
`Equivalent` uses an arbitrary permutation of that set. The challenge
imports only Mathlib and uses no generator, list of cases or search
predicate as a hypothesis.

| Part | Compared declarations in ThreeWeight.General and its subnamespaces |
| --- | --- |
| Moment bound | `square_bound`, `length32_pair_criterion` |
| Dimension and weight distribution | `Sharp32.optimal`, `spectrum` |
| Adding the all-ones word | `Sharp32.extension_spec`, `selfComplementary`, `extended_spectrum`, `complement_iff` |
| Orbit classification | `Sharp32.two_parents`, `equivalence_criterion`, `four_classes`, `class_size` |
| Minimal distance | `Parent32.short_optimal`, `forced`, `optimal_parents` |
| Group orders and counts | `Group32.parent_automorphisms`, `complement_automorphisms`, `parent_count`, `complement_count`, `same_group` |

In the orbit statement `class_size`, the parent is held fixed. In the
labelled counts every subspace on the fixed coordinates is included.
In `Parent32.forced` and `optimal_parents`, neither the all-ones word
nor a special weight distribution is assumed. All three-weight conclusions
are conditional on the stated weight restriction on the ten-dimensional
side. The distinction is necessary even at minimum distance twelve.

## Reproducing the proof

Use Bash, Python 3, Git, GNU coreutils and elan. In the directory containing
this file run `bash reproduce.sh`. The first run fetches the pinned
dependencies. The Lean version is 4.35.0. Mathlib is fixed at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. This script checks SHA256,
builds `Complete32`, replays all 69 solution modules with leanchecker,
elaborates the independent challenge and audits all twenty roots.
The only expected placeholder warnings are the twenty challenge
declarations. No solution imports the challenge. The only allowed axioms
are `propext`, `Classical.choice` and `Quot.sound`.

Fourteen altered statements must give fourteen specific type mismatches. Tests change cardinalities, spectra, parameters, complement equivalence, group orders and labelled counts. The final change would require the identity to move a word out of its own subspace.

The supplementary type tests are in `Negative.txt`. They check that
the proved terms cannot be substituted for the altered goals.
The finite witness tables and the implications proving their coverage
are Lean source files. They need no external generator at verification
time. The script does not run Comparator. To check the correspondence
between the independent challenge and solution, use
`comparator.json` and the
[pinned Palomar verification workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).
The pinned workflow requires Lean and con-ron. It also runs NanoDa as
an advisory checker on this toolchain. The local comparison requires
acceptance by all three. `VALIDATION.json` identifies the compared inputs
and the local checks.

## Attribution

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
The earlier parity argument in the shared library benefited from a
DeepSeek Flash suggestion. The proof in this submission, its formalization
and its independent agent reviews used OpenAI Codex.

# The extension spectrum of six-position planes in binary codes of length 48

Let the columns of an 8 by 48 binary generator matrix be points of
the eight-dimensional binary space. Suppose every nonzero message gives
a word of weight 20, 24 or 28. Columns may coincide or vanish. The
mass of a set of points counts **coordinate positions**.

Fix any affine plane of mass six. How many affine three-flats of mass
eight contain this plane? The number t satisfies

    t ≤ 5  or  t = 7.

The possible values, as the code and plane vary, are exactly
**0, 1, 2, 3, 4, 5, 7**. Each occurs in a code with no zero column.
Both 5 and 7 occur for different planes of the **same** full-support
matrix. In particular six is impossible. An upper bound on the mass of
one three-flat does not give this gap in the number of extensions.

## From positions to a length 42 code

A plane is the fibre over y of a linear surjection p onto six bits.
The three-flats through the plane correspond bijectively to the other
fibres. Indeed each line through y in the quotient has just one other
point z, and its inverse image is the union of the two fibres. Thus
we count fibres of mass two. Each whole fibre has four geometric points.
A size in positions throughout these files means mass, including in
the description in `PlaneDefs.lean`. This is exactly the convention in
`FlatPlane.HasPlane`. The geometric interpretation is given here,
and Lean works directly with this fibre definition.

Translate all projected columns by y. For each nonzero functional on
the quotient, pulling back along p gives a nonzero functional, and
translation either preserves the 48 bits or complements them all.
The allowed weights are closed under w ↦ 48−w. Delete the six zero
columns. The remaining 42 columns have full support and t counts
their double labels.

## The gap and its equality case

Write A and B for the weight-24 and weight-28 messages in this
six-dimensional code. For a label a let m(a) be its multiplicity.
Write A₀(a) for the number of points of A in its kernel, and similarly
for B and for the common kernel of two labels. The column character
sum at x is

    s(x) = 42 − 2 wt(x) = 2 + 40 [x=0] − 8 [x∈A] − 16 [x∈B].

Sum s and its square over the 64 messages. Character orthogonality
and the absence of zero columns give

    |A| + 2|B| = 21,      ∑ m(a)(m(a)−1) = 2|B|.

The coefficient of a nonzero character gives
A₀(a)+2B₀(a)+4m(a)=13. Applying this to distinct nonzero a,b and their
sum yields

    A₀(a,b) + 2B₀(a,b) + 2(m(a)+m(b)+m(a+b)) = 9.

In particular A₀(a) is odd and cannot be one. Otherwise choose b
detecting its unique point, contradicting oddness of A₀(a,b).
Thus m(a) ≤ 2 and the collision identity gives t=|B|.

For linear forms f,g, the number of points of A with f=g=1 is even.
The slice has size divisible by eight, and so does its intersection
with any third one-slice. Hence the weight sum on it is divisible by
eight. The weights 20 and 28 are both 4 modulo 8, which gives the
assertion. Equivalently the evaluation code on A is self-orthogonal.

Here is a short way to finish. The odd size of A is at least seven.
Indeed the nonempty one-side of a cut has even size and vector sum
zero, so has at least four points. The other side also sums to zero,
has odd size and contains at least three points. If |A|=9 its rank
must be four, by distinctness and self-orthogonality. Its complement
in the 15 nonzero points of its span is self-orthogonal too, by
subtracting the same two-slice counts. These six points then have
rank three. They omit exactly one nonzero point of their span, which
contradicts their zero vector sum. The Lean proof instead bounds the
span in the two possible cuts 4+5 and 6+3. This proves the gap.

For t=7 the seven points of A fill a three-dimensional subspace minus
zero. A double label has A₀+2B₀=5. Its kernel therefore contains
exactly three points of A and one of B.

## Compared statements

* `FlatPlane.gap` covers arbitrary allowed matrices and plane counts.
* `FlatPlane.both` supplies a common full-support witness. The explicit
  columns, two maps and their right inverses are in `PlaneSharp.lean`.
  The kernel checks all messages in four slices of 64.
* `FlatPlane.spectrum` gives the if-and-only-if statement with a full-support
  witness for every admissible value. Three more maps on the first
  matrix give 2, 3 and 4. Two additional matrices in `PlaneSpectrum.lean`
  give 0 and 1. They were found by lifting six-dimensional codes and
  are checked directly from all 48 columns each. No search output
  is accepted without proof.
* `FlatGap.doubles`, `FlatGap.fano` and `FlatGap.all_matched` prove the
  multiplicity, subspace and incidence results directly for length 42,
  with 64 messages and all column labels nonzero.

## Prior work and scope

An earlier [three-flat computation](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b9b6c9c6473792d1aa0aed3033596529a3e8e993/results/affine-eight)
provides the example matrix. The present comparison concerns the whole
family through a fixed plane and the structure of its quotient.

The smaller-code gap also admits a check against the
[linear-code database](https://zenodo.org/records/3957236) of Bouyukliev,
Bouyuklieva and Kurz. Give each nonzero message x multiplicity
(wt(x)−20)/4. The resulting 21 columns give weights 8+4m(a) at nonzero
a by counting on a(x)=1. This is a doubly even code of dimension six.
The construction is a degree-one dual transform in the sense of
[Dodunekov and Simonis, Section 5](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r37).
The [classification](https://arxiv.org/abs/2002.07826) thus bears directly
on this question. [Kurz, Table 1](https://arxiv.org/pdf/1906.02621#page=4)
gives 24 classes at length 42 and dimension six when weight 32 is also
permitted. At t=0 the length 42 quotient has distinct
columns. The two projective self-orthogonal classes with parameters
[42,6,20] already appear in
[Bouyukliev, Appendix 2](https://www.moi.math.bas.bg/~iliya/q2_d6.pdf).
The six proofs above require no classification data.
They do not classify the length 48 codes or assume all smaller codes lift.

## Reproduction

Run `bash reproduce.sh` here with Bash, Git, Python 3, GNU coreutils and
elan. The first run fetches pinned dependencies. The script checks
SHA256, builds both sides, replays all ten solution modules and audits
six roots. Only `ExtensionChallenge.lean` has intentional placeholders.
The solution never imports the challenge. Local comparison used Lean,
con-ron and NanoDa. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

The six negative tests drop the endpoint seven, replace five by six in the example, demand distinct quotient labels, change dimension three to four, omit the unique weight-28 message in a double label's kernel and replace seven by six in the equivalence. Each statement fails the type check.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

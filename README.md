# Sign, column and plane checks for the length-48 examples

This directory reproduces selected finite calculations from
[Xiao Yichen, *Dimension and column geometry of binary codes of length 48
with weights 20, 24 and 28*, aiXiv 2612.10197v2](https://aixiv.online/pdf/2612.10197v2).
The [TeX source](https://aixiv.online/src/2612.10197v2) used for transcription has
SHA256 `9d38bf95e394a64713a68eef93384509d2782156e547cd9ed71dea97518cbdd0`.

## Reproduction

Start in this directory, preserving LF line endings. Use Python 3.10 or newer
and a C++20 compiler. The two programs need only their standard libraries and
the data in this directory. For example, on Linux:

```sh
set -eu
sha256sum --check SHA256SUMS
g++ -std=c++20 -O2 -pedantic -Wall -Wextra stabilizers.cpp -o stabilizers
./stabilizers < masks.txt > local.tsv
cmp orders.tsv local.tsv
python3 -IB verify.py > local.json
cmp expected.json local.json
python3 -IB controls.py
```

The C++ step counts the four stabilizers. The Python step uses the
expected orders in its orbit sum, so run **both** steps. The last command
checks that fifteen specific corruptions are rejected for the right reasons.

## Nine-variable signs

Each row of `masks.txt` combines the two monomial lists of one row of the
eight-sign table. Bit zero is least significant. A mask contributes one
when all of its bits are present, including the empty mask. A sign is
positive when an even number of masks contribute.

We compute truth tables and unnormalized Walsh transforms. We check the
164 positive values per row, the distinct translates, the stated frequencies
with coefficient −104, and the change to the centered first model. In
`cases.json` a map has entries i, j, the columns of M, and a. Each row
is checked on all inputs as f_i(Mᵀ(x+a)) = f_j(x) and separately on all
frequencies with the corresponding phase. The counts of coefficients of
absolute value eight separate the four representatives.

| Representative | Number of coefficients of absolute value eight | Order of the affine stabilizer |
| --- | ---: | ---: |
| 1 | 303 | 768 |
| 2 | 343 | 27648 |
| 5 | 301 | 8064 |
| 6 | 323 | 1536 |

These are stabilizers of **complete signs** under invertible affine input
maps. The paper also gives a different calculation for homogeneous cubic parts.

For an automorphism f(x) = f(Bᵀx+t), the Walsh coefficients satisfy
W(u) = (−1)^(u·t) W(Bu). To enumerate B, we first group frequencies by
absolute value and the multiset of triples
(|W(v)|, |W(u+v)|, sign(W(u) W(v) W(u+v))) as v ranges over the space.
The three translation factors cancel, and B permutes the frequencies,
so every frequency stays in its group. We fix a basis favouring small
groups, then try every independent image in the right group. No coefficient
vanishes. Thus the images force the phase on this basis. Each step tests the
entire new coset against the groups and phases. Each complete basis gives
a unique map, which we check again on all 512 inputs. For each representative
we divide 512 times the order of GL(9,2) by its computed stabilizer order.
Adding these four sizes does not derive the weight distribution of the
Reed–Muller code.

## Length 48

The columns in `cases.json` are eight-bit integers. P is the projective
example, and I, II and III are the matrices in the appendices. Matrix I
comes from the earlier [FrameExample](https://github.com/Ranbaixin/three-weight-code-involutions/blob/b9b6c9c6473792d1aa0aed3033596529a3e8e993/results/affine-eight/FrameExample.lean)
example, in the column convention of the paper. For each listed move, add h by
XOR to one copy of each of the four indicated columns. The last entry
is the expected number p of equal pairs of column positions.

For the four matrices and both moved examples we check all 256 messages,
all common column translations, and the numbers of zero-sum triples and
quadruples of positions. The sums of triples shift by the translation
vector while quadruple sums stay fixed. The six examples realize all
five listed weight enumerators with full support.

For a plane of mass six, its 63 parallel partners give the 63 possible
three-flats through it. The three entries in each `extensions_by_t` list
count three-flats of mass 6, 7 and 8. We verify the seven displayed
attainments for t in {0,1,2,3,4,5,7}. Ruling out t = 6 in general needs
the separate quotient argument. For each of the six examples we enumerate
all 690,880 planes and compare the binomial moments with the formulas in
the paper. II and III have the same histogram. Their unique mass-six
planes have different extension counts, zero and one respectively.

For the larger move check we start only with P, I, II and III. For every
fully occupied plane we move one copy of each label to each other parallel
plane. The destination multiset depends only on the coset. A message that
is nonconstant on the source plane sees two ones on either plane. For a
constant message only a flip on translation can change its weight, by
four in either direction. We check the surviving lists again by direct
encoding and verify the pair and line bounds. Of 143,073 moves, 365
preserve the permitted weights. These numbers count moves, with no
equivalence test on the resulting codes.

## Sources and credit

The two input files transcribe the article's numerical tables into
decimal masks and JSON, with row names and fields for machine use.
Credit for those tables belongs to Xiao Yichen. The article and its
LaTeX source are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
That attribution and license are retained for any protected material in
the transcriptions. The MIT license covers our new software. Ranbaixin
maintains it. OpenAI Codex developed, tested and documented this
reimplementation. The paper describes the wider project's earlier use
of DeepSeek Flash and MiMo. No independent human peer review is claimed.

These are new implementations of published checks. No earlier unpublished
program, coverage proof for arbitrary signs, general extremal proof or
Lean kernel result is supplied by running this software.

# Sharp dimensions of binary codes of length t(t-1) with three allowed weights

Let t = 2^u for u at least three and n = t(t-1). Binary linear codes of length n whose nonzero weights lie in {(n-t)/2, n/2, (n+t)/2} have maximum dimension 3u, even with zero or repeated columns. Under the additional requirements of projectivity and occurrence of all three weights, dimension k is attainable exactly for 2u < k <= 3u.

For instance, lengths 56, 240 and 992 have maxima 9, 12 and 15. At length
56 the projective spectrum with all three weights is 7, 8 and 9.
The two theorems in `ExactRange.lean` use binary subspaces, Hamming
weight and equality of coordinate functionals on the whole code.

## Argument

If the dimension exceeds 3u, restrict to a subcode with N = 2t³ words.
Write s(g) for the number of unordered pairs of positions with distinct
indices whose coordinate functionals sum to g, p = s(0), M = n(n-1)/2
and Q for the sum of s(g)² off zero. For h = t/4 - 1 the integer products
(s(g)-h)(s(g)-h-1) are nonnegative. Their sum G off zero equals
Q - (2h+1)(M-p) + h(h+1)(N-1). The paired fourth moment gives

    16G = -t(2t²+13t-12) - 8p(t-1)(t-2) - 16p² < 0.

For projective codes with all three weights, sum F²+tF over the code,
where F = n-2wt. Orthogonality gives 2^k n. The zero word alone gives
n t² and a word of minimum weight contributes strictly positively.

Take a nonzero binary linear functional L on the field of order t.
Index positions by (x,y) with x nonzero and y arbitrary. Use words

    L(a x + (b - c x)y)

for arbitrary a,b and for c in a binary subspace of dimension k-2u.
Summation over y leaves at most one nonzero x contributing when c
is nonzero. When b=c=0 and a is nonzero, summation gives -t.
These sums prove injectivity. The free a,b separate positions and
exclude zero columns. For any nonzero z in the chosen subspace the
parameters (0,z,z), (0,z,0) and (z,0,0) realize the three weights.

## Context and provenance

[The paired fourth moment](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b5d33504504a27df0b21a6fa13a81a6261f903bf/results/pair-moment) builds on [an earlier Lean
project](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a5aa0a1e43f9f11ff7c0df18ec023b8891d8a46a). Both are credited in `formalization.yaml`.
The length-56 entry in Table 1 of [Kiermaier et al.](https://epub.uni-bayreuth.de/id/eprint/7176/1/s10623-022-01118-z.pdf)
is historical. In fact their Lemma 3.1(iii) already implies the upper
bound. At the critical dimension put Δ = t/2. The number of words of
weight divisible by 2Δ including zero is N - 3t² + 2t + 4tp. Its excess
over N - 4t² is 2t(t/2+1+2p), positive but not a power of two. Zero
columns may first be deleted when applying the lemma. The Lean argument
above is self-contained relative to the pinned dependencies.

## Reproduction

Run `bash reproduce.sh` in this directory with the pinned Lean toolchain.
Initial dependency downloads may require network access. This verifies
hashes, builds both sides, replays 12 solution modules
and audits both roots. Only the independent `FamilyChallenge.lean`
uses two intentional placeholders. Four negative tests change the maximum, close the strict endpoint, remove the three-weight occurrence condition or change the length.
The mechanical workflow runs the additional comparison kernels.
See `comparator.json` and `VALIDATION.json`.

## Credit and license

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

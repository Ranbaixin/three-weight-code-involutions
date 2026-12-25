# Ranks of weight-twelve spans in subcodes of binary codes of lengths 31 and 32

For each ten-dimensional binary code of length 32 with nonzero weights in {12,16,20}, determine every pair consisting of a subcode dimension and the rank of the span of its weight-twelve words. There are 29 pairs in full support and 26 with a zero coordinate. The latter spectrum holds for every binary code of length 31, dimension ten and minimum distance at least twelve. We prove sharp generation thresholds, an internal gap at dimension five, and general projection and moment bounds.

Fix the weight twelve even when the subcode has larger minimum distance. The layer then has rank zero. The parent classifications and some individual instances have prior sources. In particular, in the length-31 dual BCH example, second generalized weight eighteen gives a plane with three weight-twelve words, since its nonzero weights sum to 36. Our question asks for all ranks within each parent. We make no priority claim.

Run `python3 -IB masks.py > masks.log` using Python 3.11 or later to check the fourteen rows of masks in this document. The expected SHA256 with LF endings is `1046a9b3f460e2e70eebcfd34c4f2803a2c6fd7b897531f2cd9f36d6a2c53e6c`. This program plays no part in the formal proof.

## Theorems

See [RanksChallenge.lean](RanksChallenge.lean) and [RanksSolution.lean](RanksSolution.lean).
Only the independent challenge uses placeholders.

- Projection, moments and generation. `ThreeWeight.Ranks.projection`, `ThreeWeight.Ranks.light_multiplicity`, `ThreeWeight.Ranks.two_moments`, `ThreeWeight.Ranks.quotient`, `ThreeWeight.Ranks.generate`
- Two dimension losses and the gap at five. `ThreeWeight.Ranks.drop_two`, `ThreeWeight.Ranks.interval31`, `ThreeWeight.Ranks.gap_at_five`
- Restriction over any field. `ThreeWeight.Ranks.restrict_rank`
- Exact spectrum and threshold at length 32. `ThreeWeight.Ranks.spectrum32`, `ThreeWeight.Ranks.threshold32`
- Exact spectrum and a six-dimensional witness at length 31. `ThreeWeight.Ranks.spectrum31`, `ThreeWeight.Ranks.extremal31`

## Argument

For each ten-dimensional binary linear code \(C\) on 32 positions with all nonzero weights in \(\{12,16,20\}\), write \(z\) for the number of identically zero positions. For \(D\le C\) put \(k=\dim D\), \(H=\langle x\in D:\operatorname{wt}(x)=12\rangle\), \(r=\dim H\). The empty span has rank zero. The entries are the **sets of all attainable ranks for each fixed parent**, not pooled over parents.

| Parent | \(0\le k\le4\) | \(k=5\) | \(k=6\) | \(k=7\) | \(8\le k\le10\) |
|---|---|---|---|---|---|
| \(z=0\) | \(0,\ldots,k\) | \(0,1,2,3,4,5\) | \(4,5,6\) | \(6,7\) | \(k\) |
| \(z=1\) | \(0,\ldots,k\) | \(0,2,3,4,5\) | \(5,6\) | \(7\) | \(k\) |

These are the only cases. The second row also holds for every binary linear code of length 31, dimension ten and minimum distance at least twelve. Here the project's length-31 rigidity theorem forces the three weights. Appending a zero position preserves subcodes, dimensions and every weight level in both directions.

### An integral bound valid for any binary length

Let \(D\le C\), both of length \(n\), \(M=|C|, m=|D|, t=M/m\). For \(U=C,D\) let \(m_U(f)\) count positions inducing a given functional \(f\in U^*\), and \(z_U=m_U(0)\). Write \(P_U=\sum_{f\in U^*}m_U(f)^2\). This is the number of ordered pairs of positions with the same column, diagonals included.

For each \(f\in D^*\), restriction has exactly \(t\) preimages in \(C^*\). Summing \(2j x\le x(x-1)+j(j+1)\) for integer \(j\) over multiplicities \(x\) on this fibre gives
\[
2j m_D(f) + n \le P_C+j(j+1)t.
\]
Indeed \((x-j)(x-j-1)\ge0\), and omitted multiplicities contribute nonnegative \(x(x-1)\).

Write \(F(x)=n-2\operatorname{wt}(x)\). We have
\[
 \sum_{x\in U} F(x)(-1)^{f(x)}=|U|m_U(f),
 \qquad \sum_{x\in U} F(x)^2=|U|\sum_{f\in U^*}m_U(f)^2.
\]
Both follow by expanding \(F\) as the sum of the coordinate characters. A character sum over \(U\) vanishes unless its functional is zero.

Suppose \(D\) contains every word of \(C\) of weight strictly less than \(n/2\). If \(F\le b'\) on nonzero words of \(D\), with \(b'\ge0\), then summing \(F(x)(1+(-1)^{f(x)})\) over \(C\), keeping zero and at most \(m-1\) positive terms, gives
\[
 M(m_C(f)+z_C)\le 2(n+(m-1)b')\qquad(f\in C^*).
\]

For a second bound assume \(F(x)\ge-b\) on \(C\) with \(b\ge0\), and \(F(x)^2\le a\) on \(D\setminus\{0\}\). By orthogonality of binary characters, the first moment on \(U\) is \(|U|z_U\) and the second moment on \(C\) is \(MP_C\). Outside \(D\) we have \(F(F+b)\le0\). Summing first on \(C\), then on \(D\), yields
\[
 M(P_C+bz_C)\le m(a+bz_D)+n^2-a .
\]
Take an integer \(j>0\) satisfying \(2jt\ge b\). Use the restriction inequality at \(f=0\), multiply through by \(2j\), and discard the nonnegative term \(m(2jt-b)(P_C-n)\). Division by \(j\) gives
\[
 M\big(2(n+bz_C)-b(j+1)\big) \le 2(ma+n^2-a).
\]
This necessary condition constrains any subcode containing all the light words, with no assumption about a generator matrix or distinct columns.

The two-moment estimate before elimination also holds for signed \(b\), since the only sign required there is \(F+b\ge0\).

There is another test when the ambient code has distinct unordered sums of two different positions. Let the codimension of \(D\le C\) be at most \(s\). Suppose \(F\ge-b\) on \(D\). No light-word assumption on \(C\) is needed here. For a nonzero functional \(f\) on \(D\), at most \(2^s\) unordered pairs sum to \(f\) after restriction. Call that count \(q\). If \(f\) kills every word in \(D\) below half the length, then
\[
 \sum_{x\in D} F(x)(F(x)+b)(1-(-1)^{f(x)})\le0.
\]
The character coefficient of \(F^2\) at \(f\) is \(2q\). Writing \(y=m_D(f)\) gives \(n+y(y-1)\le P_D\le 2q+b(y-z_D)\). Completing the square yields
\[
 4(n-2q+b z_D)+(2y-b-1)^2\le(b+1)^2.
\]
Consequently, if \(4(n-2\cdot2^s+b z_D)>(b+1)^2\), the light words span \(D\), since a proper span has a nonzero annihilator.

### Applying the inequalities

Take a length-32 binary code \(D\) of dimension \(k\) whose nonzero weights lie in \([12,20]\). In this section \(H\le D\) contains all words below weight sixteen. Apply the inequalities above with \(D,H\) in place of \(C,D\), with \(M=2^k\), \(m=|H|\) and \(t=M/m\). If \(t\ge4\), use \(a=64,b=8,j=1\). We get
\[
 (48+16z_D)M\le128m+1920.
\]
If \(M\ge64\), either \(z_D\ge1\) or \(t\ge8\) would imply \(M\le60\). Otherwise \(M\le120\), so necessarily \(k=6,\dim H=4,z_D=0\). Appending a zero to any length-31 code with the same weight interval rules this out. Thus, for dimension at least six at length 31, the words of weight less than sixteen span a subcode of codimension at most one. This last bound applies even with weights thirteen, fourteen or fifteen.

For the rest of the length-32 argument assume the three-weight condition. In each subcode \(D\), take \(H\) to be the span of the words of weight twelve and write \(r=\dim H\). Then \(H\) contains all light words.

**The missing rank.** Suppose \(k=5,\ r=1,\ z_D\ge1\). For each \(f\in D^*\), only zero and a single word of weight twelve can contribute positively to \(\sum F(x)(1+(-1)^{f(x)})\). Thus \(32(m_D(f)+z_D)\le 2(32+8)=80\). Integrality forces every multiplicity to be at most one. Then \(P_D=32\), so the second moment \(32^2\) is exhausted by \(x=0\). All other weights are sixteen, a contradiction. This exclusion uses no classification or optimal parent.

**Full generation.** In the parent, the 496 unordered pair sums of distinct positions are all different. Indeed \((F^2-32)/2\) is the sum of their characters. Its mean square is \((496^2+1023\cdot16^2)/1024=496\), so every multiplicity is zero or one. In particular two zero columns are impossible. Two zero columns would give the same sum with any third position. Apply the generation test to \(D\le C\) with \(s=10-k\), \(b=8\) and \(z_D\ge z_C\). When \(k\ge8\), or when \(k=7\) and \(z_C=1\), the left side of the strict inequality is at least 96, whereas the right side is 81. Hence \(H=D\) in all these cases.

### Sufficiency

If \((k,r)\) occurs then \((u+v,u)\) occurs whenever \(0\le u\le r,\ 0\le v\le k-r\). Take \(u\) independent twelve-weight words from a basis of \(H\) selected from its generators. Adjoin a \(v\)-dimensional subspace in a complement to \(H\) in \(D\). The new subcode meets \(H\) in exactly the chosen span, which proves both inequalities for its rank. This argument works over any field for an arbitrary prescribed subset of vectors.

By the four-class theorem proved in the included modules, up to coordinate permutation the columns are \((x,x^e+c)\) over the binary polynomial basis modulo \(X^5+X^2+1\), where \(x\) runs through the field of order 32, \(e=3,5\) and \(c=1-z\). The first five rows give \((5,0)\), and full generation gives \((10,10)\). The following masks supply the remaining seeds. Each mask gives one row by summing the rows selected by its bits, low five for \(x\), high five for \(x^e+c\), constant term first.

| e | c | k | r | Masks |
|---|---|---|---|---|
| 3 | 1 | 5 | 1 | 994, 993, 804, 968, 80 |
| 3 | 1 | 5 | 2 | 994, 900, 993, 488, 624 |
| 3 | 1 | 6 | 4 | 838, 330, 656, 546, 961, 642 |
| 3 | 1 | 7 | 6 | 897, 645, 263, 408, 680, 200, 392 |
| 5 | 1 | 5 | 1 | 994, 993, 292, 648, 1008 |
| 5 | 1 | 5 | 2 | 994, 560, 993, 964, 8 |
| 5 | 1 | 6 | 4 | 323, 837, 457, 80, 833, 416 |
| 5 | 1 | 7 | 6 | 898, 260, 905, 401, 673, 195, 897 |
| 3 | 0 | 5 | 2 | 41, 823, 993, 930, 804 |
| 3 | 0 | 5 | 3 | 229, 584, 208, 993, 994 |
| 3 | 0 | 6 | 5 | 410, 985, 261, 79, 841, 69 |
| 5 | 0 | 5 | 2 | 993, 336, 994, 324, 72 |
| 5 | 0 | 5 | 3 | 993, 836, 890, 994, 968 |
| 5 | 0 | 6 | 5 | 564, 317, 380, 388, 892, 682 |

Form the binary sums indexed by \(0\le i<2^k\), the first listed mask selected by the least significant bit. Only \(i=0\) gives zero. Every twelve-weight index is less than \(2^r\). For \(k=5\) all indices \(1,\ldots,2^r-1\) have weight twelve. These checks on at most 128 words per row prove the claims together with the necessary bounds. The supplied script independently checks all masks.

At \(k=6\), the pair \((6,5)\) in full support follows from \((7,6)\). At \(k=5\), rank four follows from \((6,5)\), and rank three in full support follows from \((6,4)\). At \(k=4\), rank one follows from \((5,2)\), even for a parent with a zero column. Further restrictions give all smaller dimensions. This proves the two exact spectra.

For each fixed parent the table gives \(29\) pairs when \(z=0\) and \(26\) pairs when \(z=1\). In particular, the least dimension guaranteeing generation in all subcodes of that dimension or larger is \(8-z\). In each row there is a witness at \(k=7-z\) with \(r=k-1\). For \(c=0\), the two six-row masks give the same enumerator \(1+21X^{12}+25X^{16}+17X^{20}\) in their respective parents, by summing all 64 row combinations. Deleting the zero column gives both length-31 examples, and permutation equivalence transports them to every allowed length-31 parent.

## Reproduction

Run `bash reproduce.sh` in this directory with Git, elan, Bash, GNU
coreutils and Python 3. Fetching pinned dependencies needs network
access on the first run. The script checks SHA256, builds with
Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`, replays
134 solution modules using leanchecker, elaborates the challenge,
audits 13 roots and checks 13 deliberate type errors from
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
- [Minimum lengths for codes with given minimal primal and dual distance](https://www.moi.math.bas.bg/oc2009/a4.pdf) — Page 23 reports the two classes at length 31 and the two length-32 parents of dimension eleven. The solution includes proofs of the classifications it uses.
- [Divisible minimal codes](https://arxiv.org/abs/2312.00885v3) — Page 10 lists representatives for the two bases, their frequencies and their common automorphism order.
- [On strongly walk regular graphs, triple sum sets and their codes](https://doi.org/10.1007/s10623-022-01118-z) — Table 3.1 of the preprint lists a projective length-32 code of dimension nine and frequencies 118, 271, 122. This is an existence result for a related example.
- [Shortened Linear Codes From APN and PN Functions](https://doi.org/10.1109/TIT.2022.3145519) — Theorem 16 and Examples 17 and 18 describe coordinate shortenings including length 31. Our subcodes are arbitrary subspaces.
- [Quadratic Forms, Generalized Hamming Weights of Codes and Curves with Many Points](https://doi.org/10.1006/jnth.1996.0086) — Proposition 4.3 for m = 5 gives second generalized weight eighteen in the dual BCH example. A two-dimensional subcode attaining this value has three weight-twelve words.
- [Combinatorial t-designs from special functions](https://doi.org/10.1007/s12095-020-00442-2) — Conjecture 12 concerns generation for a different family containing the all-one word. We do not claim to settle it.
- [Generalized Hamming weights for linear codes](https://doi.org/10.1109/18.133259) — The classical statistic minimizes support size at a given dimension. Here the rank is taken inside the subcode at a prescribed weight.
- [Power moment identities on weight distributions in error correcting codes](https://doi.org/10.1016/S0019-9958(63)90189-X) — Classical moment framework. Here the character identities and restriction estimates have internal proofs.

See `formalization.yaml` for the relationship to each earlier formalization.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed. The earlier assistance included an index-swap argument
from DeepSeek Flash in the shared library and earlier checks by MiMo.
Separate Codex sessions contributed the independent agent reviews.

# Six-dimensional sections of cubic signs of sum -184

A sign has values +1 and -1. Cubic and quadratic mean degree at most three and two, respectively, in the binary exponent. Write D_v g(x) = g(x+v)g(x).

The radical of a sign consists of the directions in which its multiplicative derivative is constant. Autocorrelation is the sum of the multiplicative derivative.

## six_split

A nine-bit cubic sign g of sum -184 has an affine six-dimensional section of sum -36. Its parameter space splits as a direct sum U + W of two three-dimensional subspaces. There are distinguished points a in U and b in W. The sign at (r,s) is positive exactly when exactly one of r = a and s = b holds. It is negative at (a,b).

## profiles_at

For each nonzero direction v with autocorrelation 256 and radical of D_v g of size 128, after translating g there exist independent linear forms A,B vanishing on v for which D_v g is negative precisely at A=B=0. A third form L satisfies L(v)=1. In the other three fibres of (A,B), there exist six-dimensional sections parallel to the common kernel of A,B,L whose sums are (-36,-36,-20) or (-36,-28,-28) up to permutation.

## triples

For three six-bit cubic signs f,g,h with pointwise products fg and fh quadratic, if their sums are in nondecreasing order and total -92, the ordered sum triple is (-36,-36,-20) or (-36,-28,-28).

## bias

Pointwise multiplication of a six-bit cubic sign by a quadratic sign preserves its integer sign sum modulo 8.

The two profiles are alternatives. Attainment of both and the full affine classification are outside these four statements.

## Reproduction

Run `bash reproduce.sh` with the specified Lean toolchain. The initial
dependency fetch may require a network connection. The script verifies
hashes, builds both sides, replays all 42 solution modules and audits the
four roots. Only `TwistChallenge.lean` uses intentional proof placeholders.
Changing the sum from -184 to -182 in the input to six_split fails type checking. See `comparator.json` and `VALIDATION.json`. The
mechanical workflow also runs the independent comparison kernels.

## Provenance

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/f2d92f751eff32636fd6ee32ed39d996ef1da53a). The standalone project reuses the substantive Lean proofs of this pinned revision. The comparison file independently defines the terms and states the four results.

[Previous comparison project](https://github.com/Ranbaixin/three-weight-code-involutions/tree/ffb20a1c2cfb8a62c14d3cd50e3ac0f2dba4f6c7/results/twist48). Same project and proof inputs. This revision expands the mathematical descriptions and reproduction checks.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

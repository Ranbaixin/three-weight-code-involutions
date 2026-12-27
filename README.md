# Pair sums and a puncturing test for binary codes of length 48

How much can the first few moment conditions tell us about coincident columns? This supplement collects two bounds on the label of an unordered pair of positions and an exact calculation for a small integer relaxation. They use the same code parameters but answer different questions.

## Statements

Let $C$ be an eight-dimensional binary linear code of length 48. Every nonzero word must have weight 20, 24 or 28. We do not require each weight to occur. Zero and repeated columns are allowed. No symmetry is assumed.

Write $c_i$ for evaluation at coordinate $i$, viewed as a linear functional on $C$. For a functional $a$, put

$$s(a)=\#\{(i,j): i<j,\ c_i+c_j=a\},\qquad p=s(0).$$

The pairs are counted with their coordinate multiplicities. In characteristic two, $p$ counts pairs of equal columns.

| Lean target | Hypotheses and conclusion | Proof |
|---|---|---|
| `Tests48.oneLabel` | For $a\ne0$, $p-8\le s(a)\le16-p$. | [Pointwise](Pointwise.lean) |
| `Tests48.fourLabels` | For distinct nonzero $a,b$, $s(0)+s(a)+s(b)+s(a+b)\le25$. | [Plane](Plane.lean) |
| `Tests48.punctureTable` | For the predicate below, the greatest feasible integer $p$ is 12 for $0\le z\le3$ and 9 for $z=4$. There is no feasible integer for $z=5$. | [Puncture](Puncture.lean) |

[Vocabulary](Vocabulary.lean) defines the test quantities directly. [Challenge](Challenge.lean) states the three targets and [Solution](Solution.lean) proves them using the existing lemmas. The exercises in Challenge are the only proof holes. There is no import of Challenge in the solution.

## Why the bounds hold

For $x\in C$, write $\chi_a(x)=(-1)^{a(x)}$ and $W(x)=48-2\,\mathrm{wt}(x)$. Expanding the square of the column sum gives

$$F(x)=\frac{W(x)^2-48}{2}=\sum_a s(a)\chi_a(x)
=8-32[\mathrm{wt}(x)=24]+1120[x=0].$$

By character orthogonality the sum of $F\chi_a$ is $256s(a)$. The zero label therefore gives $A_{24}=99-8p$. At a nonzero label the sum lies between $1120-32A_{24}$ and $1120+32A_{24}$. Dividing by 256 gives $p-8\le s(a)\le 16+3/4-p$. Since $s(a)+p$ is an integer, its upper bound rounds down to 16.

Now use $H=(1+\chi_a)(1+\chi_b)$. The three labels $a,b,a+b$ are nonzero, so $H$ is nonnegative, has sum 256 and takes the value 4 at zero. Thus $\sum_x F(x)H(x)\le8\cdot256+1120\cdot4=6528$. The left side is 256 times the four-label sum. Integrality gives the second bound.

## What the table measures

Let $z$ denote a proposed number of zero columns. After those columns are removed, the length is $n=48-z$. The integer variables $A,B,D$ represent frequencies at weights 20, 24, 28. Require them to be nonnegative with

$$A+B+D=255,\qquad 48+8A-8D=256z,$$
$$48^2+64(A+D)=256(48+2p),\qquad p\ge\binom{z}{2}.$$

For $1\le j\le4$ form the coefficient of $t^j$ in

$$\sum_{w\in\{0,20,24,28\}} A_w(1-t)^w(1+t)^{n-w},\qquad
(A_0,A_{20},A_{24},A_{28})=(1,A,B,D).$$

Require each of the four coefficients to be nonnegative and divisible by 256. The definition uses the equivalent binomial sums. These are the **only** dual coefficients used here.

| $z$ | Largest $p$ in this test | Witness $(A,B,D)$ |
|---:|---:|---|
| 0 | 12 | (123, 3, 129) |
| 1 | 12 | (139, 3, 113) |
| 2 | 12 | (155, 3, 97) |
| 3 | 12 | (171, 3, 81) |
| 4 | 9 | (175, 27, 53) |
| 5 | none | — |

The third theorem quantifies over this arithmetic predicate. It proves the endpoints and supplies witnesses for the relaxation. It does not construct codes, prove sufficiency, formalize a general MacWilliams theorem or treat $z>5$. For actual codes the [separate sharp bound](https://github.com/Ranbaixin/three-weight-code-involutions/tree/3934af210549baf2634fa865643a2f10c584e88f/results/p4) is $p\le4$.

## Reproduction

Use a clean checkout, Python 3.10 or later and the toolchain selected by `lean-toolchain` (Lean 4.35.0). The manifest fixes Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The first command below retrieves the public dependencies and cache.

```sh
lake exe cache get
lake env python3 -I reproduce.py
```

The script checks the SHA256 list, independently enumerates the integer test using polynomial multiplication, builds eight modules in a temporary directory and runs leanchecker on them. It compares the six transitive axiom lists with the permitted set, checks ten positive examples and requires ten altered signatures to cause type mismatches. Some edits weaken a bound. The negative tests detect a type change, regardless of the truth of the edited statement. The replay never needs the example matrices. For a conventional Lake build use `lake build Solution`. The three target names and allowed axioms are also in [comparator.json](comparator.json).

To run only the integer enumeration use `python3 -I verify.py`. Optionally download [cases.json at the fixed S7 revision](https://github.com/Ranbaixin/three-weight-code-involutions/blob/cfb0b359e07552d7af42d467e0f3e36a3bbf41d3/cases.json) and pass its local path to `python3 -I verify.py --cases /path/to/cases.json`. The script verifies the file hash and checks the two inequalities for all 255 nonzero labels and 32,385 distinct unordered pairs of such labels in each of four examples. These checks illustrate the statements. The proofs cover arbitrary codes satisfying the hypotheses.

## Provenance and scope

The [existing MIT appendix](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a9e42d8936228455bd95b872dfe47c54418d71a0/results/triple-count) supplies the unchanged CodeSpec, Moments and Energy files. This edition extracts two existing general bounds, omits obsolete special cases and includes the pre-existing arithmetic table. The standalone statements, checks and exposition link those results without any priority claim. No article text or example data are bundled. The optional examples are transcriptions of tables by Xiao Yichen in [aiXiv 2612.10197v2](https://aixiv.online/pdf/2612.10197v2). Their [attribution and change notes](https://github.com/Ranbaixin/three-weight-code-involutions/blob/cfb0b359e07552d7af42d467e0f3e36a3bbf41d3/README.md) and [CC BY 4.0 terms](https://creativecommons.org/licenses/by/4.0/) apply separately.

Ranbaixin maintains this [MIT-licensed](LICENSE) software. OpenAI Codex developed the Lean arguments and the verification material and prepared this edition. Earlier exploratory work included a DeepSeek Flash observation about the special case $p=10$. The wider project also used MiMo V2.6 Flash and Pro for exploration and checks. Independent Codex sessions reviewed the mathematics and source origins. No language-model judgment or external table is an axiom of these proofs.

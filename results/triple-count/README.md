# Translated column triples in binary codes of length 48 and dimension eight

This standalone project is the C2 code appendix for the translated count in the length-48 study.
The single Lean theorem [`Triple48.totals`](TranslateSolution.lean#L14) proves both identities.
The companion results on affine subspaces and optimal flags have separate comparison projects.

## Statement

Let $C\leq\mathbb F_2^{48}$ be a binary linear code of dimension **eight** whose nonzero words
have weights in $\{20,24,28\}$. The hypotheses require only containment of the weight set.
No condition of full support, projectivity or coordinate symmetry is imposed.

For each coordinate position $i$, let $g_i\in C^*$ be the evaluation map $x\mapsto x_i$.
Here $C^*=\operatorname{Hom}_{\mathbb F_2}(C,\mathbb F_2)$ is the linear dual of the code.
In Lean, `u : C →+ ZMod 2` gives exactly such a functional because additivity over the binary
field implies linearity. Fix **any** $u\in C^*$, including zero and labels absent from the
columns. Write

$$
m=\#\{i:g_i=u\},\qquad p=\#\{(i,j):i<j,\ g_i=g_j\}.
$$

Both numbers count positions with their multiplicities. In the formal statement
$g_i+g_j=0$ expresses equality of labels in characteristic two.

Both triple counts use the equation $g_i+g_j+g_k=u$ in $C^*$.

- $O_u$ counts ordered triples of positions. Positions may repeat and a slot may carry $u$.
- $T_u$ counts triples with $i<j<k$ and $g_i\ne u$, $g_j\ne u$, $g_k\ne u$.

The two integer identities are

$$
O_u=420+64m,\qquad 6T_u=420-80m-6mp+2m^3.
$$

## Proof

Put $W(x)=\sum_i(-1)^{g_i(x)}=48-2\operatorname{wt}(x)$. For $x\ne0$ this lies in
$\{8,0,-8\}$. Thus $W^3-64W$ vanishes away from zero and takes the value
$48^3-64\cdot48=107520$ at zero. Multiply by $(-1)^{u(x)}$ and sum over $x\in C$.
By character orthogonality, the cubic term contributes $256O_u$ and the linear term
contributes $64\cdot256m$. Dividing the difference by $|C|=256$ gives the first identity.

For the second, remove the ordered solutions with a target label in any slot.
For a specified target slot the remaining two labels must agree. The number of ordered
equal-label pairs is $48+2p$, including the diagonal. Each of the three events therefore
has size $m(48+2p)$. Any two target slots force the third to have the same label.
Each pairwise intersection and the triple intersection have size $m^3$.
Inclusion–exclusion leaves $O_u-3m(48+2p)+2m^3$ solutions.
Two equal labels would force the remaining label to equal $u$, so the surviving labels
and hence the positions are distinct. Every increasing triple accounts for exactly six
orderings, giving the second formula.

## Formalization and checks

The [challenge](TranslateChallenge.lean#L39) defines the model independently of the solution.
Its one proof hole belongs to the comparison statement. The solution does not import it.
[Triples.lean](Triples.lean) proves the character identity and counts equal pairs.
[Distinct.lean](Distinct.lean) implements the six permutations and inclusion–exclusion.
The [configuration](comparator.json) compares the conjunction at `Triple48.totals`.

With elan, Git, Bash, GNU coreutils, Python 3 and access to the pinned Lean and Mathlib
dependencies, run the following in `results/triple-count`.

```bash
bash reproduce.sh
```

The script checks the SHA256 manifest, builds with Lean 4.35.0, replays the six solution
modules with `leanchecker`, checks the challenge and audits the allowed axioms
`propext`, `Classical.choice` and `Quot.sound`. It also checks that [the negative control](Negative.txt)
fails with a type mismatch when the ordered constant is changed from 420 to 421.

[VALIDATION.json](VALIDATION.json) records earlier local verification of the same proof
inputs, including the default Lean kernel, con-ron in verified mode and NanoDa. The shell
script runs the Lean checks only. For the comparison with independent kernels, the
[full preflight workflow](https://github.com/PalomarRegistry/PalomarSubmission/blob/b3d78093e93301e243d36678236afbfa3bced66a/.github/workflows/submission.yml)
uses the project and configuration paths above. Preflight is a mechanical check.
It does not establish submission, registration or peer review.

## Prior work and scope

Kiermaier, Kurz, Solé, Stoll and Wassermann, [*On strongly walk regular graphs, triple sum
sets and their codes*](https://doi.org/10.1007/s10623-022-01118-z), *Designs, Codes and
Cryptography* **91** (2023), 645–675, §2.3, especially [Theorem 2.7](https://arxiv.org/pdf/2012.06160#page=7),
give a triple-sum-set characterization in a projective setting with exactly three nonzero
weights. Their defining counts concern a set and nonzero targets. This appendix retains
coordinate multiplicities, includes the zero target and excludes all target-labelled slots
in the second count. It uses character sums and inclusion–exclusion. No priority claim is made.

- [Earlier length-48 development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/38ab7fa5e2b6672a8a1fb0cc45fc3fe16574b366) supplies `CodeSpec.lean` and `Moments.lean`
  unchanged. The dimension-nine full-support zero-target theorem in `Moments.lean` has
  different hypotheses.
- [Repeated-column development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1e3e96fdd80dfd161d61ff130e292514090de7be) supplies `Energy.lean` unchanged and contains
  the same copies of the first two files. Each shared file appears once in this project.

## Credits and license

Ranbaixin maintains this [MIT-licensed project](LICENSE). OpenAI Codex assisted with the mathematical derivation, Lean proofs, verification and editing. DeepSeek Flash, MiMo V2.6 Flash and MiMo V2.6 Pro supported earlier exploration and checks across the wider project. Model output is not a proof premise.
The [formalization metadata](formalization.yaml) records the source relationships.

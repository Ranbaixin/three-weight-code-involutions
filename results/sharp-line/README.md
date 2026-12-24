# Four coordinate positions on an affine line in a binary code of length 48

In a binary linear code of length 48 and dimension eight with all nonzero weights in {20,24,28}, at most four coordinate positions lie on one affine line in the dual. The count includes multiplicities, and four is attainable. The proof also excludes projective binary codes of length 43 and dimension seven with nonzero weights in the same set.

## Compared statements

* `lineMaximum` is a greatest-value theorem. For a coordinate i, write g(i)
  for its evaluation functional. The target counts a set of positions j
  such that every codeword with x(a) = x(b) has x(j) = x(a).
  Equivalently g(j) + g(a) belongs to the span of g(b) + g(a).
  Over the binary field the only possible labels are g(a) and g(b).
  A line with only one occupied point is included by taking equal anchors.
  A line with no occupied point contributes zero. Zero labels are allowed.
* `noProjective43` excludes a seven-dimensional binary subspace on 43
  positions with the specified weights and pairwise distinct, nonzero
  coordinate functionals.

## Proof

The [plane theorem](https://github.com/Ranbaixin/three-weight-code-involutions/tree/bebc54f8fbc8b26e5ab3e537dbdce712a244a63e/results/plane-six) and its [earlier development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/6e2c84dce9f99568d4f141eb1df0441d2fa9ca23)
bound every plane by six positions. Suppose a line has at least five.
Choose two different labels spanning the line, enlarging a single point
if necessary. Adding any position off the line gives a plane, so the
line has exactly five positions. Translate one anchor to zero and restrict
to the seven-dimensional kernel of the difference of the anchors. This
complements some words and preserves the allowed weights. Delete five
blank positions. Two equal remaining columns would give a plane with
at least seven positions. The remaining code is projective.

For the length-43 code the first two moments force 87, 27 and 13 words
of weights 20, 24 and 28. The middle layer together with zero is the
support of a Boolean function of degree at most three and weight 28.
A small derivative and a split into slices force a nonzero period or
containment in a hyperplane. Correlation identities exclude both cases.
The four-position witness uses two doubled labels in the plane example.
The projection argument needs five positions to force projectivity.

In the [proof of Lemma 5.10, p. 16](https://arxiv.org/pdf/1203.1527v4#page=16),
Freibert and Kim use the [Bouyukliev–Jaffe classification](https://www.sciencedirect.com/science/article/pii/S0012365X00001254)
to rule out a binary [43,7,20] code with nonzero weights 20, 24 and 28.
The lemma itself concerns the dual distance of a self-complementary
[48,10,20] subcode of the extended quadratic residue code.
The Lean theorem `noProjective43` independently proves the projective
case of the length-43 exclusion without using classification tables.
The counts above show why all three weights would occur.
The length-48 theorem `lineMaximum` allows zero and repeated columns.

## Reproduction

Run `bash reproduce.sh` here with Bash, Git, elan, Python 3 and GNU
coreutils. Initial dependency setup needs network access. The script
checks digests, builds `LineSharp`, replays all 23
solution modules with leanchecker and audits both theorem roots.
`LineChallenge.lean` imports only Mathlib. Its two placeholders are
isolated from the solution. `Negative.txt` is a separate test input.

Changing dimension seven to six prevents application of the original theorem. This tests the hypothesis type. Changing the greatest value from four to three or five also fails.

`VALIDATION.json` describes the local checks. Use `comparator.json`
with the [pinned workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
for the independent kernel comparisons.

## Assistance and licensing

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

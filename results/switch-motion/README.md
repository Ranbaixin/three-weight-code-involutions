# Minimum motion and coset switches on binary groups

Let G be an abelian group in which every element added to itself gives zero. Give an ordered pair (x,y) the color A(x+y). The coloring may include loops. A permutation preserves this coloring if it preserves the color of every ordered pair.

## One prescribed displacement

The criterion allows any u. For the support statements fix a nonzero u. Put T = {v | A(v+u) differs from A(v)} and H = span(T ∪ {u}). A switch moves x by u on a chosen subset and fixes every other point. It is a permutation exactly when membership is unchanged on adding u. For a pair at separation v, the color can change only if exactly one endpoint moves and v belongs to T. This proves [the criterion](Switch.lean) that admissible sets are precisely the unions of H-cosets. In a finite group the [minimum positive support](CosetMotion.lean) is therefore |H| for this fixed nonzero u. The minimizing supports for u are precisely the individual cosets. No property of the source of the coloring is used.

## A sign produces switches

Write R(v) for the autocorrelation of an integer-valued g. If R(v+u) differs from R(v), there must be a pair of points x, x+v at both of which translation by u changes g. Indeed, add the summands at x and x+u before comparing the two correlations. The paired sums agree if either value is unchanged. See [Correlation](Correlation.lean).

Suppose g takes values ±1 and R(u) equals half the group size. Then g changes on a quarter of all points. Assume H has index four and every translation in H multiplies the sign x ↦ g(x)g(x+u) by a constant. The constant is one by the nonzero sum. Hence the change set is a single coset of H, and u lies in H. Switching any H-coset therefore preserves R and any coloring obtained from R. It moves exactly one quarter of the points. A nonidentity affine permutation moves at least half, so these switches are nonaffine. See [Quarter](Quarter.lean) and [SwitchBound](SwitchBound.lean).

## A sharp certificate for all displacements

For integer weights A, write W for the convolution power of order r, including the identity at r = 0. Weight-preserving permutations preserve all these powers by [a change of variables](WalkBound.lean). If π moves x to x+u, every point in x+E(u) must move, where E(u) = {v | W(v+u) differs from W(v)}. The underlying distinguishing-number bound is classical. Compare [Kivva, Observation 4.5.10](https://math.uchicago.edu/~bkivva/files/thesis.pdf#page=69). The argument applies to every r.

Assume |E(u)| ≥ t > 0 for all nonzero u. Call a nonzero direction u tight when |E(u)| = t. For every tight u assume that the span H defined above has size t. Switching H itself is valid, so E(u) is contained in H. For a tight u the two sets are equal. For a color-preserving permutation moving exactly t points, each moved point x with displacement u therefore gives a tight direction. The support equals x+E(u) = x+H. This recovers the same subgroup H from each moved point. If two moved points with separation z in H have distinct displacements u and v, the walk weight is unchanged between z and z+u+v. But E(u+v) is contained in H since both u and v are in H and both shifts preserve the walk weight outside H. Its size is at least t, a contradiction. No hypothesis about distinctness of the spans is necessary. Conversely any switch of one coset for a tight direction attains t. See [AllMinima](AllMinima.lean). Without a tight direction no color-preserving permutation moves exactly t points. The size condition is necessary for this exact list of minimizers. Apply the reverse implication of the classification to the switch on the subgroup for each tight direction, then count its support.

## Relation to previous work

For ordinary Cayley graphs compare [the generalized wreath condition, Definition 4.1](https://arxiv.org/abs/1306.3747).
Here the displacement is prescribed and every admissible support for it
is determined. The [distinguishing argument](https://math.uchicago.edu/~bkivva/files/thesis.pdf) is known.
The size test addresses equality among all color-preserving permutations.
The [earlier sign problem](https://github.com/Ranbaixin/three-weight-code-involutions/tree/eb1a92e5d3e83e8ee8245fb05d8d3264d148740d/results/twist48) motivated this question and supplied
the build configuration. The proof imports no earlier classification.
No finite table is needed. This package makes no claim about the
automorphism group of a particular graph.

## Reproduction

Run `bash reproduce.sh` with Bash, Git, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays all seven solution modules, audits the seven roots
and checks the altered statements in `Negative.txt`.
Only the independent `GraphChallenge.lean` has intentional proof holes.
The solution does not import this file. See `VALIDATION.json`,
`comparator.json` and the [comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

The negative tests raise the walk lower bound, prescribe the origin coset, replace the quarter fraction and shift the subgroup size by one. Each altered target must reject the supplied proof.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

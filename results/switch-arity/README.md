# When two directions suffice for local linearity but three detect an obstruction

Let \(G\) be a finite abelian group in which \(x+x=0\) for every \(x\). This includes the zero group. Assign each ordered pair \(x,y\) the color \(A(x+y)\) in an arbitrary set, including a color on the diagonal. Throughout fix \(u\ne0\) and put
\[
 T=\{v:A(v+u)\ne A(v)\},\qquad H=\langle T\cup\{u\}\rangle.
\]
A switch moves selected points by \(u\) and fixes the rest. We require it to be a color-preserving bijection fixing zero. Denote it by \(\pi(x)=x+f(x)u\) with \(f\) Boolean. By the switch criterion the function \(f\) is constant on \(H\)-cosets, with \(f(0)=0\). We compare it with **additive** color-preserving bijections \(L\). They fix the origin. When testing a tuple we ask for one \(L\) agreeing with \(\pi\) at all its entries, allowing a different \(L\) for different tuples.

## Results

1. On each ordered pair, including a repeated point, such an \(L\) exists.
2. There is an ordered linearly independent triple whose image is linearly independent and on which no such \(L\) exists if and only if \(|H|>2\) and \(\pi\) is not additive.
3. For the particular map that fixes \(H\) and translates its complement by \(u\), the condition is exactly \(2<|H|\) and \(2|H|<|G|\). This map always fixes zero and preserves the coloring bijectively.

Linear independence means that all seven nonempty subsums are nonzero. This describes three directions, or four points when the origin is counted. Unrestricted affine interpolation at three points does not impose the origin condition.

## Proof

Let \(q:G\to G/H\) be the quotient map. Any linear functional \(\lambda:G/H\to\mathbb F_2\) gives a suitable additive switch \(L(x)=x+\lambda(qx)u\). The factor \(q(u)=0\) makes this map an involution. On any two given vectors the desired labels are consistent, since equal cosets have equal labels and the zero coset has label zero.

On three vectors \(x,y,z\), one may still use this construction unless
\[
 h=x+y+z\in H,\qquad f(x)+f(y)+f(z)=1 \pmod 2.
\]
Indeed, the only remaining possible linear relation among their three quotient vectors has all coefficients one. The formal proof constructs the required kernel directly. Take an entry \(x\) with label one, replacing each other entry \(t\) of label zero by \(t+x\). The three new cosets avoid zero and their sum avoids zero when the displayed exception is absent. Adjoin both differences from \(x\) to \(H\), then take a maximal subgroup containing this extension but avoiding \(x\). Each vector outside that subgroup lies in the coset of \(x\), since adjoining the vector would put \(x\) in the subgroup. This gives a hyperplane with the requested functional. When all labels vanish take the identity.

In the exceptional case the sum of the images is \(h+u\). Independence on both sides forces \(h\ne0,u\), so \(|H|>2\). If the switch itself is additive, it already provides a common map on every triple.

Conversely suppose \(|H|>2\) and the switch is not additive. Pick \(x,y\) witnessing nonadditivity. Then \(x,y,x+y\) are outside \(H\), and
\[
 \pi(x)+\pi(y)+\pi(x+y)=u.
\]
There is an \(h\in T\setminus\{0,u\}\), since otherwise \(H\) would have size two. Put \(z=x+y+h\). The three quotient vectors are distinct and nonzero. Their lifts have sum \(h\), while the images under the switch have sum \(h+u\). Both triples are independent. Every interpolating additive map would send \(h\) to \(h+u\). Preservation of the pair \((0,h)\) rules this out.

Finally, the switch on the complement of \(H\) fails additivity exactly when there are two different nonzero cosets. This is equivalent to \(2|H|<|G|\).

## Boundary examples

In binary coordinates written as bit masks, use displacement \(u=1\). Take \(A\) to be the indicator of \(\{2\}\). Then \(H=\{0,1,2,3\}\). On sixteen points the complement switch gives incompatible independent triples \((4,8,14)\) and \((5,9,15)\). Their sums are 2 and 3. On eight points the index is two and the switch is additive. For the constant coloring on eight points one has \(|H|=2\) and the complement switch is not additive, but no incompatible triple remains independent on both sides.

## Scope

The [earlier switch criterion](https://github.com/Ranbaixin/three-weight-code-involutions/tree/13e2b7fdbfef9f06c5801627ee7016cc14a3825e/results/switch-motion) supplies Switch.lean and CosetMotion.lean. This work concerns the three-point obstruction for the full group of additive color symmetries. The pair interpolation is related to the abelian permutation group phenomenon in [Churikov and Ponomarenko, Example 1](https://arxiv.org/abs/2011.12011). Our additional test requires independence both before and after applying the permutation. No novelty claim is made.

No particular sign, graph order, finite classification table or computed automorphism group is used. The applications to the four nine-dimensional signs are separate calculations.

For comparison with generalized wreath products see [Dobson, Spiga and Verret, Definition 4.1](https://arxiv.org/abs/1306.3747).

## Reproduction

Run `bash reproduce.sh` with Git, Bash, elan, Python 3 and GNU coreutils.
The first build fetches the pinned dependencies. The script checks hashes,
builds both sides, replays seven modules, audits the three roots and
checks three altered statements in `Negative.txt`. Only the independent
`ArityChallenge.lean` uses intentional proof holes. The solution does
not import the challenge. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

The negative tests ask for interpolation on triples instead of pairs or weaken one of the two strict inequalities. Each must reject the supplied proof.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

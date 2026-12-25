# Dimension and divisibility obstructions for binary central weight sets

All six results concern binary linear codes. Let C be a subspace of the binary vector space of length n and let k be its dimension over the two-element field. Put N = 2^k and F(x) = n - 2 wt(x), where wt is Hamming weight. Suppose one integer b satisfies F(x) = 0 or F(x)^2 = 2b for every nonzero x in C. Then N(2n^2 - (b+1)^2) <= n^4 - 2bn^2. Under the same hypothesis, if n is even then 2N divides n^3 - 2bn.

## Proof outline

Write F as the sum of the n sign characters of the coordinate functionals on C.
The code may have zero columns or repeated columns, and some of the allowed weights may be absent.
For every nonzero word the weight hypothesis makes both F^4 - 2b F^2 and F^3 - 2b F vanish.
At zero we have F(0) = n, so their sums over C are n^4 - 2bn^2 and n^3 - 2bn, respectively.

For the first sum write F^2 = a + R, where a counts ordered pairs of equal coordinate functionals,
including the diagonal. The remaining n^2 - a pairs index nontrivial characters whose sum R has mean zero.
By character orthogonality the sum of R^2 counts matching characters with a factor of N.
Each pair matches at least itself and its distinct reverse. Therefore

    sum R^2 >= 2N(n^2 - a),
    sum (F^4 - 2b F^2) >= N(2n^2 - (b+1)^2 + (a-b-1)^2).

Drop the final square. For the even-length assertion write F^2 = n + 2G, with G the sum over pairs of
distinct positions in increasing order. Orthogonality makes both the sum of F and the sum of GF
multiples of N. As n - 2b is even, the sum of (n - 2b) F + 2GF is a multiple of 2N.

## Formal scope

The independent statements are in CentralChallenge.lean. Only the challenge contains placeholders. The solution imports no challenge. The compared roots are

- ThreeWeight.General.dimension_obstruction
- ThreeWeight.General.cubic_divisibility
- ThreeWeight.General.length32
- ThreeWeight.General.length40
- ThreeWeight.General.length96
- ThreeWeight.General.ruledOut

## Verification

Run bash reproduce.sh here with elan, Git, GNU coreutils, Python 3 and network access for the pinned dependencies. This builds the proof, replays the solution, checks the challenge and audits all roots. It also requires the altered statement in Negative.txt to fail with a type mismatch.

For the external comparison, use comparator.json with the [full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). VALIDATION.json records the local checks and the axiom dependencies. The standalone shell script does not invoke the external kernels.

[Related source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a5aa0a1e43f9f11ff7c0df18ec023b8891d8a46a). No priority claim is made.

## Assistance

OpenAI Codex assisted with mathematical analysis, Lean development, verification and editing. The wider project previously used DeepSeek Flash and MiMo V2.6 Flash and Pro for exploration and checks. Only proof terms and the stated axioms support the compared conclusions. No human peer review is claimed.

[Background](https://doi.org/10.1007/s10623-022-01118-z).

## Consequences and provenance

The length 32, 40 and 96 cases give dimension bounds 10, 10 and 12 for nonzero weights drawn from {12,16,20}, {16,20,24} and {40,48,56}, respectively. No optimality is asserted. For each (n,k,t) below the dimension cannot reach k for nonzero weights in {(n-t)/2,n/2,(n+t)/2}.

(120, 12, 24), (160, 13, 16), (168, 13, 24), (192, 12, 24), (192, 14, 16), (216, 13, 24), (24, 12, 8), (32, 11, 8), (64, 14, 16), (72, 12, 24), (96, 13, 16).

For lengths 32 and 40 take b = 32 in the fourth-moment inequality. At dimension at least 11
the left side is at least 1964032 and 4323328 respectively, whereas the right side is 983040
and 2457600. At length 96 take b = 128 in the cubic divisibility test. The residue of
96^3 - 256 * 96 modulo 2^14 is 8192, excluding dimension at least 13.

In the eleven triples above k denotes a proposed lower bound on the actual dimension D.
Lean splits the list into these eleven cases. In each case n and t are even, t <= n, and the
three displayed weights give F equal to t, 0 and -t, in that order. Taking b = t^2/2,
the cubic theorem would make n^3 - t^2 n divisible by 2^(D+1), hence by 2^(k+1) if D >= k.
In each row the residue modulo 2^(k+1) is exactly 2^k. The proof checks nondivisibility
case by case in the kernel.

The earlier project already contains the fourth moment inequality and the first two length bounds. This package adds the even-length divisibility theorem and its applications. DeepSeek Flash suggested a parity argument by interchanging two positions. Codex generalized it and proved it via unordered pairs. Numerical guesses are not premises.

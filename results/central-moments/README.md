# Dimension and divisibility obstructions for binary central weight sets

Write N=2^k and F=n-2w for a binary code of length n and dimension k. If F=0 or F^2=2b on each nonzero word for a fixed integer b, then N(2n^2-(b+1)^2) <= n^4-2bn^2. For even n, 2N divides n^3-2bn.

## Proof outline

The constant term of F squared counts ordered coincident columns, including the diagonal. Pairing each remaining ordered pair with itself and its reverse gives a lower bound on the fourth moment. Complete the square. For the cubic obstruction use F squared equal to n plus twice an integral character sum. Orthogonality supplies N and parity supplies another factor two. Zero or repeated coordinates and missing weights are allowed.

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

The length 32, 40 and 96 cases give dimension bounds 10, 10 and 12 for weights drawn from {12,16,20}, {16,20,24} and {40,48,56}, respectively. No optimality is asserted. For each (n,k,t) below the dimension cannot reach k for weights in {(n-t)/2,n/2,(n+t)/2}.

(120, 12, 24), (160, 13, 16), (168, 13, 24), (192, 12, 24), (192, 14, 16), (216, 13, 24), (24, 12, 8), (32, 11, 8), (64, 14, 16), (72, 12, 24), (96, 13, 16).

The earlier project already contains the fourth moment inequality and the first two length bounds. This package adds the even-length divisibility theorem and its applications. DeepSeek Flash suggested a parity argument by interchanging two positions. Codex generalized it and proved it via unordered pairs. Numerical guesses are not premises.

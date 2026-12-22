# Eight positions on an affine three-flat in the dual of a binary code

At length 48 and dimension eight, suppose all nonzero binary codewords have weight 20, 24 or 28. At most eight coordinate positions have labels in any translate of the span of three dual vectors. A full-support example attains eight.

## Proof outline

Restrict to a five-space in the joint kernel of the three directions. All covered labels restrict to one form. A nonnegative character defect and its Fourier coefficients rule out multiplicity nine or higher. Four doubletons on the first eight positions give equality. The offset need not be a column, and directions may be dependent. For a separate numerical check, the binary Griesmer sum in dimension five at distance twenty is 20 + 10 + 5 + 3 + 2 = 40. The affine offset is handled in the Lean proof.

## Formal scope

The independent statements are in AffineChallenge.lean. Only the challenge contains placeholders. The solution imports no challenge. The compared roots are

- Flat48.bound
- Flat48.sharp

## Verification

Run bash reproduce.sh here with elan, Git, GNU coreutils, Python 3 and network access for the pinned dependencies. This builds the proof, replays the solution, checks the challenge and audits all roots. It also requires the altered statement in Negative.txt to fail with a type mismatch.

For the external comparison, use comparator.json with the [full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). VALIDATION.json records the local checks and the axiom dependencies. The standalone shell script does not invoke the external kernels.

[Related source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1e3e96fdd80dfd161d61ff130e292514090de7be). No priority claim is made.

## Assistance

OpenAI Codex assisted with mathematical analysis, Lean development, verification and editing. The wider project previously used DeepSeek Flash and MiMo V2.6 Flash and Pro for exploration and checks. Only proof terms and the stated axioms support the compared conclusions. No human peer review is claimed.

[Background](https://doi.org/10.1109/18.133259).

## Reused project material

The definitions, moment and energy arguments and the eight-row example build on this project's [earlier proof](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1e3e96fdd80dfd161d61ff130e292514090de7be). The MIT notice in this tree covers the supplied project files. External dependencies retain their own licenses.

# A dimension transfer for complementary divisible binary codes

Let q divide n and 0 < d ≤ n. A q-divisible binary linear code of length n and dimension k with all nonzero weights in [d,n-d] exists exactly when a q-divisible binary linear code of length n and dimension k+1 containing the all-one word exists with minimum distance at least d. The dimension maxima differ by one.

A reusable formulation of the coordinate-kernel and all-one extension construction.

## What to check

The file ComplementChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at ComplementSolution.lean proves the following declarations.

- AdjoinOnes.dimension_iff
- AdjoinOnes.maximum_transfer

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/ca3007332d65a8ca0196421b19ac6a4f57dc2481). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

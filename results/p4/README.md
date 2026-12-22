# Sharp column collision and central weight bounds at length 48

For binary linear codes of length 48 and dimension eight with nonzero weights in {20,24,28}, at most four unordered pairs of positions induce identical functionals and at least 67 words have weight 24. A single full-support code attains both bounds.



## What to check

The file ExactChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at ExactSolution.lean proves the following declarations.

- collisionExtrema

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1e3e96fdd80dfd161d61ff130e292514090de7be). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

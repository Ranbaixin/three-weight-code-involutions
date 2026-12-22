# A sharp bound for doubly even self-complementary binary codes of length 48

Among binary linear codes of length 48 containing the all-one word, with every weight divisible by four and minimum distance at least 20, the largest dimension is nine.

Corollary of the unrestricted bound by taking a coordinate kernel and adjoining the all-one word.

## What to check

The file SharpChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at SharpSolution.lean proves the following declarations.

- ThreeWeight.maximum_self_complementary_arbitrary

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a9cae104efbb084eecd798661539ed4724056f42). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

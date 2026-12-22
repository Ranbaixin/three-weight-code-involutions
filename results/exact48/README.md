# Four affine classes of cubic signs with 164 positive values in nine variables

On the nine-dimensional binary space, signs with total sum -184 and quadratic multiplicative first differences fall into exactly four classes under invertible affine changes of input. The four representatives are distinguished by their Walsh spectra. For a sign g the weight-164 Boolean function is (1+g)/2.



## What to check

The file ExactChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at ExactSolution.lean proves the following declarations.

- ThreeWeight.Unrestricted.Four.exact_classification

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/f2d92f751eff32636fd6ee32ed39d996ef1da53a). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

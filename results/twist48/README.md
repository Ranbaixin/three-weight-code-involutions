# Six-dimensional sections of cubic signs of sum -184

A nine-bit cubic sign of sum -184 admits a six-dimensional affine section of sum -36 with a split shape. At every nonzero direction with autocorrelation 256 and derivative radical of size 128, the three sections in the positive derivative region have sums (-36,-36,-20) or (-36,-28,-28) up to permutation. Additional roots treat quadratic twists and ordered triples. The compared roots do not assert attainability of both profiles.

These are structural results used in the classification. The classification itself has a separate comparison target.

## What to check

The file TwistChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at TwistSolution.lean proves the following declarations.

- SliceStatement.Unrestricted.Twist.six_split
- SliceStatement.Unrestricted.Twist.profiles_at
- SliceStatement.Unrestricted.Twist.triples
- SliceStatement.Unrestricted.Twist.bias

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/f2d92f751eff32636fd6ee32ed39d996ef1da53a). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

# Six coordinate positions on an affine plane in the dual of a binary code

For binary linear codes of length 48 and dimension eight with nonzero weights in {20,24,28}, at most six coordinate positions map into one affine plane in the dual. Positions are counted with multiplicity. An explicit code and plane attain six.



## What to check

The file PlaneChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at PlaneSolution.lean proves the following declarations.

- planeMaximum

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/6e2c84dce9f99568d4f141eb1df0441d2fa9ca23). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

The equality kernel of three occupied coordinates is the common kernel of their two differences. Its annihilator is their linear span of differences. Thus the condition on the selected positions describes the affine span of the three coordinates. Take an affine basis of the occupied part of any plane, repeating anchors if necessary. Empty planes contribute zero.

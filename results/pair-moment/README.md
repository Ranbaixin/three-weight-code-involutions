# A paired fourth moment identity and integer bounds for binary codes

In a binary linear code of length n and dimension k assume each nonzero word x has n-2 wt(x) in {0,t,-t}. Write p for the number of equal coordinate pairs and M for n choose two. An integer Q satisfies 4·2^k Q = n^4 + t²(2^k(n+2p)-n²) - 2^k(n+2p)² and Q ≥ (2h+1)(M-p)-h(h+1)(2^k-1) for every integer h. The Lean root quantifies h before the witness. The identity fixes Q uniquely.

A reusable counting identity. No priority claim is made for moment or tangent methods.

## What to check

The file Challenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at PairFamily.lean proves the following declarations.

- ThreeWeight.General.Pairs.moments

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a5aa0a1e43f9f11ff7c0df18ec023b8891d8a46a). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

No priority claim is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.

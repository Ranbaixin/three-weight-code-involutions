# Reproducing the packed data for short binary codes

The Lean verifiers compare large integers. This companion reconstructs the
integers from the underlying matrices, coordinate choices and field operations.
It checks the numbers already used in
[ShortBinaryCodes](https://github.com/LeanPool/lean-pool/tree/12d0e6e6caee7d506b85187e1ebe19ccbac0a926/LeanPool/ShortBinaryCodes).
No Lean files are generated or changed.

## Quick start

Use Python 3.10 or later, its standard library and a fresh working directory.
Keep both checkouts in sibling directories. In these commands `cert` is the
directory containing this README. Skip the first block if you already have
the exact Lean Pool tree in `proof`. Use a recent Git with sparse checkout.
The sparse fetch downloads this project and Git metadata.

```sh
git init -q proof
git -C proof remote add origin https://github.com/LeanPool/lean-pool.git
git -C proof fetch --quiet --no-tags --depth=1 --filter=blob:none origin \
  12d0e6e6caee7d506b85187e1ebe19ccbac0a926
git -C proof sparse-checkout set --no-cone \
  /LeanPool/ShortBinaryCodes/ /LeanPool/ShortBinaryCodes.lean /LeanPool/projects/short-binary.yaml
git -C proof -c core.autocrlf=false checkout -q --detach FETCH_HEAD
```

The remaining commands work offline. Keep LF line endings and use a new
output directory outside both trees.

```sh
(cd cert && sha256sum -c SHA256SUMS)
python3 -IB cert/verify.py proof --out replay
(cd replay && sha256sum -c ../cert/OUTPUTS.sha256)
python3 -IB cert/controls.py proof
```

The second command alone regenerates and verifies all seven output files.
The two `sha256sum` commands offer a separate check with GNU coreutils.
The last command runs 18 negative controls, including a packed bit flip,
a mask permutation, an altered definition outside the numeric fields and
an attempt to reuse an output directory. It uses a temporary copy.

## Which number answers which question?

| Question | Inputs and calculation | Output |
|---|---|---|
| How are the five-step walks encoded? | [Graph witnesses](graph.md) from a field basis, a matching permutation and two group actions | 425 packed words, 25 blocks and 24 joins in `graph/` |
| How many four-sets lie in exactly two weight-12 supports? | [Reconstruction](rebuild.md) for 20 marked codes | 40 tables, 640 masks and 20 answers in `rebuild/` |
| How many four-sets meet every weight-20 support? | [Transversals](samples.md) for four complements, five further models and a boundary case | 20 tables, 320 masks and ten answers in `samples/samples.json` |

For example, `Rebuild32Q2Check32` gives 10,050 for the second question.
For the third, `Hyper32Sample4` and `Hyper32Sample5` agree in weight
distribution but give 160 and 272. The last example lies outside the
nine-entry catalogue. Keep the word column in `graph/rows.tsv` as text
or arbitrary-precision integers. The 64,511 endpoints reached by the
five-step walks include endpoints also reachable in fewer steps.

## Scope and provenance

The input is pinned to Lean Pool commit
[`12d0e6e6caee7d506b85187e1ebe19ccbac0a926`](https://github.com/LeanPool/lean-pool/commit/12d0e6e6caee7d506b85187e1ebe19ccbac0a926)
from [PR 1728](https://github.com/LeanPool/lean-pool/pull/1728).
The input fingerprint is the SHA-256 of 417 LF-terminated lines sorted
by project-relative path from the repository root, each containing the
lowercase SHA-256, two spaces and the path. This includes
`LeanPool/ShortBinaryCodes.lean`, all 415 files in
`LeanPool/ShortBinaryCodes/` and `LeanPool/projects/short-binary.yaml`.
The tools read data from these files without executing them. A change
in the frozen project requires a new comparison.

The checks cover the listed numeric certificates. The completeness of
the classifications, metric interpretation and general statements remain
in the Lean development. These scripts do not check Lean proofs. The
[earlier checks](https://github.com/Ranbaixin/three-weight-code-involutions/tree/fa92670dc3da26343989ac849e58abba7549b277)
cover selected final statistics for codes of lengths 31 and 32.
This companion targets the internal packed arrays and walk encodings.

The scripts and documentation here are MIT-licensed. Ranbaixin maintains
this project. OpenAI Codex developed the software and documentation and
performed separate computational checks. The source project's
[formalization record](https://github.com/LeanPool/lean-pool/blob/12d0e6e6caee7d506b85187e1ebe19ccbac0a926/LeanPool/ShortBinaryCodes/formalization.yaml)
describes earlier DeepSeek and MiMo assistance in the wider project.
The Lean Pool port uses Apache-2.0 and retains the original MIT notices.
This package contains no Lean sources. No human peer review is claimed.

When citing a run, record the commit of this tool, the pinned Lean Pool
commit and the hash of `OUTPUTS.sha256`.

# Translated column triples in binary codes of length 48 and dimension eight

This C2 code appendix gives an independent Lean 4 comparison project for two counts of triples of coordinate positions in a binary linear code. Both counts allow arbitrary column multiplicities and any target in the linear dual.

- [Statement, proof and reproduction instructions](results/triple-count/README.md)
- [Comparison theorem](results/triple-count/TranslateChallenge.lean) and [proof](results/triple-count/TranslateSolution.lean)
- [Sources and AI assistance](results/triple-count/formalization.yaml)

The comparison project covers the translated count in the length-48 study. Its companion results on affine subspaces and optimal flags are separate.

From the repository root, run `bash results/triple-count/reproduce.sh` with the prerequisites listed in the guide. The proof sources are available under the [MIT license](LICENSE).

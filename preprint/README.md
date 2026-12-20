# A sharp dimension bound for binary codes of length 48 with weights 20, 24 and 28

Ranbaixin · 20 December 2026 · Preprint v1

[PDF](https://github.com/Ranbaixin/three-weight-code-involutions/releases/download/preprint-48-v1/codes48-v1.pdf) · [Versioned release](https://github.com/Ranbaixin/three-weight-code-involutions/releases/tag/preprint-48-v1) · [LaTeX](codes48.tex) · [BibTeX](citation.bib) · [Verification summary](verification.txt)

The upper bound of eight applies to binary linear codes with all nonzero weights in the stated set. It allows repeated or zero columns and assumes no symmetry. The code in Section 6.2 is projective and attains the bound with all three weights present. The second maximum, for doubly even self-complementary codes of length 48 with minimum distance at least 20, is nine.

This is a self-published research preprint with a computer-assisted proof. The projective Lean result has explicit hypotheses `Coverage` and `NoColumns`. The external computations underpin those hypotheses. The reduction from arbitrary columns is also outside the formal proof. The earlier common-cycle theorem has a separate unconditional Lean proof. Earlier repository metadata and registration files refer to the original involution work.

Section 2 applies [Kurz’s uniqueness theorem](https://doi.org/10.3934/amc.2020074) after translating two equal columns to zero and deleting them. Appendix B supplies alternative arguments for this step.

## Reproduce

Work from the root of the extracted source archive. The mathematical code is pinned to [revision 7ef55a9](https://github.com/Ranbaixin/three-weight-code-involutions/tree/7ef55a9c520d49e9fcbda409d8e1ae18d735ae41). The v1 commit adds the manuscript, an audit of its numbers, citation information and documentation.

The following commands need Bash, Python 3.10 or later and a C++20 compiler. They run offline.

```sh
bash unrestricted/replay.sh --finite
python3 -B repeated.py
python3 -B check_example.py
python3 -B preprint/audit.py
```

The first command recomputes the signed polynomial representatives, the two coverage counts and both column searches. The next checks the repeated-column threshold and projection. The third evaluates the generator. The fourth reads the printed polynomial masks, counts and column list directly from `codes48.tex` and checks them against the programs and their expected output. It checks numerical consistency, without establishing completeness of the proof by itself.

For the Lean checks, install the pinned Lean toolchain and use the manifest in the repository root.

```sh
lake exe cache get
bash unrestricted/replay.sh --lean
lake build Projection
lake env leanchecker --verbose Projection
lake env lean --stdin <<'LEAN'
import Certificate
import Projection
#print axioms ThreeWeight.additive_collision
#print axioms ThreeWeight.projection_impossible
#print axioms ThreeWeight.Example8.projective
#print axioms ThreeWeight.Example8.realizes
LEAN
```

The release verification used the pinned toolchain, a prebuilt Mathlib cache and a fresh compilation of the 20 modules in the verification record in an offline working directory. The 28 axiom reports include the four additional declarations above. They do not imply that the two computational hypotheses have been proved in Lean.

Build the paper with `tectonic preprint/codes48.tex`. The distributed PDF was compiled with Tectonic 0.17.0. The LaTeX source is self-contained and has no external bibliography or figure files. Fetching TeX packages may require network access on the first build. To verify downloaded release files, put the three named assets together and run `sha256sum -c SHA256SUMS`.

## Attribution

Ranbaixin directed the project. OpenAI Codex contributed to the mathematics, implementation, verification and drafting. No independent human peer review is claimed. The source and accompanying documentation use the repository's [MIT license](../LICENSE). Citations and credit for the cubic classification, published data and earlier coding-theory results appear in the paper and [research notes](../UNRESTRICTED.md).

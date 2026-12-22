# A sharp dimension bound for binary codes of length 48 with weights 20, 24 and 28 (Lean sources)

Prove inside Lean 4 that IsGreatest {k : ℕ | ∃ C : ThreeWeight.Code, ThreeWeight.AllowedWeights C ∧ Module.finrank (ZMod 2) C = k} 8. Length 48, binary linear, all nonzero weights in {20,24,28}. No symmetry, full support, distinctness or realization assumption. Both attainment and upper bound are required.

This is the unrestricted dimension theorem of the earlier computational preprint, with the finite search dependencies removed. A separate formalization derives the self-complementary corollary by adjoining the all-one word.

## Scope and verification

A binary code is a linear subspace of the 48-dimensional coordinate space. Weight counts nonzero coordinates. The maximum includes both a universal upper bound and a witness. The standalone challenge has intentional specification holes and only Mathlib imports. See the exact declaration list in comparator.json.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build CompleteSolution CompleteChallenge
lake env leanchecker CompleteSolution
lake comparator --config=comparator.json
~~~

Use the pinned toolchain and manifest with Comparator and its export dependencies installed. The project uses AI-assisted research and proof development with OpenAI Codex. Additional model-assisted reviews do not constitute human peer review. See formalization.yaml for the source preprint and the project disclosure.

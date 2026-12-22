# A sharp dimension bound for doubly even self-complementary binary codes of length 48 and minimum distance at least 20 (Lean sources)

Binary length 48 linear codes containing the all-one word with all nonzero weights at least 20 and divisible by four have exact maximum dimension 9. No symmetry or projectivity.

This is a corollary of the unrestricted dimension-eight theorem in the same preprint. Adjoining the all-one word raises dimension by one. A coordinate-zero section reverses the dimension change and forces the upper weight bound 28. The shared proof is included here. The registry target is the self-complementary result only.

## Scope and verification

A binary code is a linear subspace of the 48-dimensional coordinate space. Weight counts nonzero coordinates. The maximum includes both a universal upper bound and a witness. The standalone challenge has intentional specification holes and only Mathlib imports. See the exact declaration list in comparator.json.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build SharpSolution SharpChallenge
lake env leanchecker SharpSolution
lake comparator --config=comparator.json
~~~

Use the pinned toolchain and manifest with Comparator and its export dependencies installed. The project uses AI-assisted research and proof development with OpenAI Codex. Additional model-assisted reviews do not constitute human peer review. See formalization.yaml for the source preprint and the project disclosure.

# Twelve ordered five-row candidates

The [length-32 classification](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32) uses a table of twelve candidates. Its search proves coverage. This supplement checks the converse and verifies that the table has twelve distinct entries.

## What the table counts

[The definitions](Clique32Defs.lean) fix twenty positions, starting at bit zero. A valid row is a natural number below $2^{19}$ with Hamming weight ten. XOR with 1047552 and with each of fifteen masks must give weight eight or twelve in every test.

For a tuple $(a,b,c,d,e)$, require $a$ to lie in the given list of fourteen representatives and $b<c<d<e$. There is no ordering condition between $a$ and the other rows. All five rows and their ten pairwise XORs must be valid. The XOR of all five rows must equal 1023.

Both targets live in `ThreeWeight.General.Clique32`.

* `constraints_iff` proves that these conditions hold exactly when the tuple belongs to `solutions`.
* `twelve_distinct` proves that the list has length 12 and contains no duplicates.

The count concerns ordered tuples. Reduction to representatives and classification up to coordinate permutations are separate arguments.

[Challenge](Challenge.lean) imports only the data and elementary definitions. Its two exercise holes are isolated from [the solution](Clique32Exact.lean), which uses [row coverage](Clique32Rows.lean), [the forward implication](Clique32.lean) and kernel reduction.

## Reproduction

With Python 3.10 or later, check the manifest and run an [independent enumeration](verify.py) using complementary XOR pairs.

```sh
sha256sum --strict --check SHA256SUMS
python3 -IB reproduce.py static
```

For the full check, use Linux with namespaces enabled, Lean 4.35.0 and the [locked packages](lake-manifest.json) already built. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put `leanchecker`, `leanexport`, `con-ron`, `nanoda_bin` and `bwrap` on the executable path. Choose a fresh output directory.

```sh
lake env python3 -IB reproduce.py full --out replay
python3 -IB reproduce.py check --out replay
```

`full` builds and replays four modules, checks axioms and tests both signatures. It exports each side independently and requires [Lake Comparator](comparator.json) to accept the solution with Lean, con-ron and NanoDa. Four controls change the connective, the length, the distinctness clause or the XOR constant. Rejection detects changed statements or definitions regardless of their truth. `core` stops before export. `check` verifies saved results without launching Lean.

## Credit

Ranbaixin is the project author and maintainer. The three prerequisite modules, toolchain selection, dependency manifest and [MIT license](LICENSE) come unchanged from the linked revision. This edition preserves both proofs from an earlier companion file in the same project. No priority claim is made.

OpenAI Codex helped develop the proofs and prepared this edition and its checks. The wider project also used DeepSeek Flash and MiMo V2.6 Flash and Pro in earlier work. No model judgment is a proof premise. Dependencies retain their own licenses.

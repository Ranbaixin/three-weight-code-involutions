# Finite checks for binary codes of lengths 31 and 32

These seven programs reproduce numerical checks for seven
[Lean developments](SOURCES.md). For example, two of the twenty
incidence systems share a four-subset count of 10,050. A search
finds five isomorphisms between them.

## Run the checks

Work from the root of this tree on Linux with Bash, GNU coreutils,
CPython 3.11 or later and a C++20 compiler accessible as `c++`.
Use a local temporary directory that permits execution of the three
compiled programs. No network access, model or Lean installation is needed.

```sh
sha256sum --strict -c SHA256SUMS
python3 -IB controls.py
bash run.sh ../check-output
```

Choose a new output directory outside this tree. Its parent must already
exist. `run.sh` refuses to overwrite existing results. It rebuilds all
seven tables, compares their bytes with the reference digests and checks
relations between the tables. Each run uses its own temporary build
directory. The programs do not read the expected answers to generate
their tables.

To check earlier outputs, use `python3 -IB verify.py ../check-output`.
Keep LF line endings. Inspect any differences, since formatting changes
also change the digest. The algebraic checks alone do not cover every
entry. `controls.py` alters one value in each of seven temporary tables,
checks that the digest and mathematical checks both reject it, and tests
missing and extra files.

## What the numbers mean

| Directory | Computation | Scope |
| --- | --- | --- |
| [all32](all32) | Enumerate 1,024 complements for each exponent, 3 and 5. Compare weight frequencies and orbits under 4,960 explicit permutations. | The group and parent classification are proved separately. |
| [short31](short31) | Check identities, dual weight profiles, incidences and syndrome distances. Of 15 cyclic generators, 12 give minimum distance 12. | The orbits here use coordinate multipliers. Full permutation equivalence needs the reduction in the proof. |
| [layers32](layers32) | Count distances for both parents and in ten specified cases. Nine of the ten have a nonempty layer at distance 12. | The case with parameter 272 serves as a negative control. |
| [geometry32](geometry32) | Compute intersection profiles, graph distances, common-neighbour counts and a flag count. | The component size 64,512 for each type also uses the group and orbit arguments. |
| [missed32](missed32) | Record six weight counts and the quotient layers for each of twenty representatives. | The mark denotes the replacement column. Exhaustiveness is a separate claim. |
| [rebuild32](rebuild32) | Count four-subsets that lie in exactly two minimum supports. Compute incidence symmetries and the five isomorphisms in the ambiguous case. | All 32 positions are retained. Isomorphism of incidence systems alone does not establish code equivalence. |
| [rank32](rank32) | Check the listed row masks, the rank of the weight-12 span and a punctured length-31 example. | A span with no weight-12 vectors has rank zero. This program does not search every subcode. |

The [expected tables](expected) serve as regression data. No table is a
premise of the Lean proofs. See [the sources](SOURCES.md) for fixed
commits, input data and the scope of each comparison.

## Maintenance and attribution

Ranbaixin maintains this software. OpenAI Codex developed and checked
the programs, prepared the data and documentation, and contributed to
the associated formal proofs. Earlier work on shared material involved
DeepSeek Flash and MiMo. The proof projects record their own disclosures
in `formalization.yaml`. Automated review does not constitute human
peer review.

The [MIT license](LICENSE) applies to this software. Please cite the
exact commit of this tree and the relevant proof sources when reporting
results.

# Lean proofs for short binary codes and related finite structures

This is a guide to 199 named Lean declarations in 23 fixed source versions. Each source link points to a specific commit. Several declarations may contribute to one mathematical result.

## How to find a proof

1. Open the [theorem list](THEOREMS.md) and search for the Lean name. **Statement** takes you to the challenge. **Proof** takes you to the implementing theorem, including when the solution imports it from another module.
2. In the tables below, the title opens the original project. **Metadata** opens the project record for attribution and scope. **Registry** links identify the matching version where available in this snapshot. An empty cell makes no claim about later inclusion.
3. To reproduce a result, check out the full commit. All listed projects specify Lean 4.35.0. The [tab-separated table](theorems.tsv) gives the URL and SHA256 of the dependency manifest and a digest of each whole proof file.

## How to cite a version

Use [BibTeX](sources.bib) or [CSL JSON](sources.csl.json) with the key in the table. Preserve the Git revision and URL in the rendered citation. The entries refer to the software. For a mathematical result, cite the relevant paper separately and consult its references. A source date is included only for an explicit release.

## Length 48 and column geometry

| Project at fixed commit | Citation key | Details | Registry |
|---|---|---|---|
| [A sharp dimension bound for binary codes of length 48 with weights 20, 24 and 28](https://github.com/Ranbaixin/three-weight-code-involutions/tree/07725e890628d3189b0e930a7cffec02674656d8) | `Ranbaixin07725e890628` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/07725e890628d3189b0e930a7cffec02674656d8/formalization.yaml) | [PALOMAR-2026-12-22-000080](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000080&version=1) |
| [A sharp bound for doubly even self-complementary binary codes of length 48](https://github.com/Ranbaixin/three-weight-code-involutions/tree/1564bbd9686c0a7440ae3596ec4eedbd840dfe96/results/selfsharp48) | `Ranbaixin1564bbd9686c` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/1564bbd9686c0a7440ae3596ec4eedbd840dfe96/results/selfsharp48/formalization.yaml) | [PALOMAR-2026-12-23-000026](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000026&version=1) |
| [Sharp column collision and central weight bounds at length 48](https://github.com/Ranbaixin/three-weight-code-involutions/tree/3934af210549baf2634fa865643a2f10c584e88f/results/p4) | `Ranbaixin3934af210549` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/3934af210549baf2634fa865643a2f10c584e88f/results/p4/formalization.yaml) | [PALOMAR-2026-12-22-000131](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000131&version=1) |
| [Four coordinate positions on an affine line in a binary code of length 48](https://github.com/Ranbaixin/three-weight-code-involutions/tree/6bf7ca0d2693bb620a53fc97b361f1eb0d81df24/results/sharp-line) | `Ranbaixin6bf7ca0d2693` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/6bf7ca0d2693bb620a53fc97b361f1eb0d81df24/results/sharp-line/formalization.yaml) | [PALOMAR-2026-12-25-000151](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000151&version=1) |
| [Six coordinate positions on an affine plane in the dual of a binary code](https://github.com/Ranbaixin/three-weight-code-involutions/tree/bebc54f8fbc8b26e5ab3e537dbdce712a244a63e/results/plane-six) | `Ranbaixinbebc54f8fbc8` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/bebc54f8fbc8b26e5ab3e537dbdce712a244a63e/results/plane-six/formalization.yaml) | [PALOMAR-2026-12-23-000028](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000028&version=1) |
| [The extension spectrum of six-position planes in binary codes of length 48](https://github.com/Ranbaixin/three-weight-code-involutions/tree/bf874f1c308772527960d20506abfce3b35f74b4/results/flat-extensions) | `Ranbaixinbf874f1c3087` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/bf874f1c308772527960d20506abfce3b35f74b4/results/flat-extensions/formalization.yaml) | [PALOMAR-2026-12-25-000092](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000092&version=1) |
| [Compatible optimal flags of two binary codes at length 48](https://github.com/Ranbaixin/three-weight-code-involutions/tree/5a26bf18f66075e6efeeed538b67d2afe33152e6/results/flag-hierarchy) | `Ranbaixin5a26bf18f660` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/5a26bf18f66075e6efeeed538b67d2afe33152e6/results/flag-hierarchy/formalization.yaml) | [PALOMAR-2026-12-23-000149](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000149&version=1) |
| [Translated column triples in binary codes of length 48 and dimension eight](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a9e42d8936228455bd95b872dfe47c54418d71a0/results/triple-count) | `Ranbaixina9e42d893622` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/a9e42d8936228455bd95b872dfe47c54418d71a0/results/triple-count/formalization.yaml) |  |

## Lengths 31 and 32

| Project at fixed commit | Citation key | Details | Registry |
|---|---|---|---|
| [Four equivalence classes of extremal binary three-weight codes of length 32](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32) | `Ranbaixinb5b03fa2e36f` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32/formalization.yaml) | [PALOMAR-2026-12-25-000088](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000088&version=1) |
| [Optimal binary linear codes of length 31, their extensions and duals](https://github.com/Ranbaixin/three-weight-code-involutions/tree/70b018a91c5991613918af09e6b358010a866490/results/short31) | `Ranbaixin70b018a91c59` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/70b018a91c5991613918af09e6b358010a866490/results/short31/formalization.yaml) | [PALOMAR-2026-12-25-000089](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000089&version=1) |
| [Extendible binary codes of length 32, their covering layers and their parents](https://github.com/Ranbaixin/three-weight-code-involutions/tree/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32) | `Ranbaixin091ed00cb3a7` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/formalization.yaml) | [PALOMAR-2026-12-25-000153](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000153&version=1) |
| [Intersections, antipodes and graph symmetries of binary codes of length 32](https://github.com/Ranbaixin/three-weight-code-involutions/tree/71a6fc80472392de89286a99d0f87ee7c3a3ab7a/results/geometry32) | `Ranbaixin71a6fc804723` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/71a6fc80472392de89286a99d0f87ee7c3a3ab7a/results/geometry32/formalization.yaml) | [PALOMAR-2026-12-25-000090](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000090&version=1) |
| [A missing position in the minimum supports of binary codes of length 32](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32) | `Ranbaixina698599030e5` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32/formalization.yaml) | [PALOMAR-2026-12-25-000091](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000091&version=1) |
| [Reconstructing binary codes of length 32 from their minimum supports](https://github.com/Ranbaixin/three-weight-code-involutions/tree/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32) | `Ranbaixindb890ac47b84` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32/formalization.yaml) |  |
| [Ranks of weight-twelve spans in subcodes of binary codes of lengths 31 and 32](https://github.com/Ranbaixin/three-weight-code-involutions/tree/25b8b64c79877e19a6fe0eb375bc4f3728d39cf3/results/rank32) | `Ranbaixin25b8b64c7987` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/25b8b64c79877e19a6fe0eb375bc4f3728d39cf3/results/rank32/formalization.yaml) | [PALOMAR-2026-12-25-000154](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000154&version=1) |

## Cubic functions and six-dimensional slices

| Project at fixed commit | Citation key | Details | Registry |
|---|---|---|---|
| [Four affine classes of cubic signs with 164 positive values in nine variables](https://github.com/Ranbaixin/three-weight-code-involutions/tree/20f65804df4f29a3df11abf5afcaf6beea2726ee/results/exact48) | `Ranbaixin20f65804df4f` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/20f65804df4f29a3df11abf5afcaf6beea2726ee/results/exact48/formalization.yaml) | [PALOMAR-2026-12-23-000025](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000025&version=1) |
| [Six-dimensional sections of cubic signs of sum -184](https://github.com/Ranbaixin/three-weight-code-involutions/tree/eb1a92e5d3e83e8ee8245fb05d8d3264d148740d/results/twist48) | `Ranbaixineb1a92e5d3e8` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/eb1a92e5d3e83e8ee8245fb05d8d3264d148740d/results/twist48/formalization.yaml) | [PALOMAR-2026-12-25-000214](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000214&version=1) |

## Length 42

| Project at fixed commit | Citation key | Details | Registry |
|---|---|---|---|
| [Weight 28 in binary codes of length 42 and minimum distance at least 20](https://github.com/Ranbaixin/three-weight-code-involutions/tree/9751004c469015f77bfb67bb945adad39dc65884/results/distance42) | `Ranbaixin9751004c4690` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/9751004c469015f77bfb67bb945adad39dc65884/results/distance42/formalization.yaml) | [PALOMAR-2026-12-25-000157](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000157&version=1) |
| [The joint spectrum of a heavy word and the positive weight-28 frequency in length 42](https://github.com/Ranbaixin/three-weight-code-involutions/tree/251a294fe87b3eaf2bb4e3abfbe304702c2e404d/results/heavy42) | `Ranbaixin251a294fe87b` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/251a294fe87b3eaf2bb4e3abfbe304702c2e404d/results/heavy42/formalization.yaml) | [PALOMAR-2026-12-25-000188](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000188&version=1) |

## Moments and dimension bounds

| Project at fixed commit | Citation key | Details | Registry |
|---|---|---|---|
| [Dimension and divisibility obstructions for binary central weight sets](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b3d9404e59256f296b92d05609049e7417ad46c5/results/central-moments) | `Ranbaixinb3d9404e5925` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/b3d9404e59256f296b92d05609049e7417ad46c5/results/central-moments/formalization.yaml) |  |
| [Sharp dimensions of binary codes of length t(t-1) with three allowed weights](https://github.com/Ranbaixin/three-weight-code-involutions/tree/5b32b9dbdf925235100af43c76c2f71bd57337f9/results/pair-spectrum) | `Ranbaixin5b32b9dbdf92` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/5b32b9dbdf925235100af43c76c2f71bd57337f9/results/pair-spectrum/formalization.yaml) |  |

## Switches on binary groups

| Project at fixed commit | Citation key | Details | Registry |
|---|---|---|---|
| [Minimum motion and coset switches on binary groups](https://github.com/Ranbaixin/three-weight-code-involutions/tree/13e2b7fdbfef9f06c5801627ee7016cc14a3825e/results/switch-motion) | `Ranbaixin13e2b7fdbfef` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/13e2b7fdbfef9f06c5801627ee7016cc14a3825e/results/switch-motion/formalization.yaml) |  |
| [Pair interpolation and independent triples for switches on binary groups](https://github.com/Ranbaixin/three-weight-code-involutions/tree/0bf846eaf0b831ebd86f49e3dc311b6c182b1764/results/switch-arity) | `Ranbaixin0bf846eaf0b8` | [Metadata](https://github.com/Ranbaixin/three-weight-code-involutions/blob/0bf846eaf0b831ebd86f49e3dc311b6c182b1764/results/switch-arity/formalization.yaml) |  |

## Attribution

Ranbaixin maintains these sources. Codex assembled this guide and checked the links against fixed versions. The individual project records and source documentation describe AI assistance with the original projects. Earlier work included OpenAI Codex and, for some projects, DeepSeek and MiMo.

The [MIT license](LICENSE) covers this guide. Each linked project retains its own license. No upstream Lean Pool implementation or registry report is redistributed here. Check the files in this branch with `sha256sum --check SHA256SUMS`.

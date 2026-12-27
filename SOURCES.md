# Sources for the finite checks

Each link below selects an immutable Git commit of
[Ranbaixin/three-weight-code-involutions](https://github.com/Ranbaixin/three-weight-code-involutions).
The linked statements specify the mathematical results. Each corresponding
project also provides a proof, environment pins, a reproduction script,
attribution and license information. The checks here use explicit finite
inputs and do not depend on a running registry service.

| Computation | Statements and proof directory | Program in this tree |
| --- | --- | --- |
| [all32](all32/complements.py) | [Four equivalence classes of extremal binary three-weight codes of length 32](https://github.com/Ranbaixin/three-weight-code-involutions/blob/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32/AllChallenge.lean) · [`b5b03fa2e36f`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/b5b03fa2e36fa4416cd42e3bd2340ebb8b403c24/results/all32) | Additional computation |
| [short31](short31/crosscheck.py) | [Optimal binary linear codes of length 31, their extensions and duals](https://github.com/Ranbaixin/three-weight-code-involutions/blob/70b018a91c5991613918af09e6b358010a866490/results/short31/ShortChallenge.lean) · [`70b018a91c59`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/70b018a91c5991613918af09e6b358010a866490/results/short31) | Additional computation |
| [layers32](layers32/crosscheck.cpp) | [Extendible binary codes of length 32, their covering layers and their parents](https://github.com/Ranbaixin/three-weight-code-involutions/blob/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32/LayersChallenge.lean) · [`091ed00cb3a7`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/091ed00cb3a73479eff9cb6dc79dedcc3e699905/results/layers32) | Additional computation |
| [geometry32](geometry32/crosscheck.cpp) | [Intersections, antipodes and graph symmetries of binary codes of length 32](https://github.com/Ranbaixin/three-weight-code-involutions/blob/71a6fc80472392de89286a99d0f87ee7c3a3ab7a/results/geometry32/GeometryChallenge.lean) · [`71a6fc804723`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/71a6fc80472392de89286a99d0f87ee7c3a3ab7a/results/geometry32) | [Identical source](https://github.com/Ranbaixin/three-weight-code-involutions/blob/71a6fc80472392de89286a99d0f87ee7c3a3ab7a/results/geometry32/crosscheck.cpp) |
| [missed32](missed32/quotient.cpp) | [A missing position in the minimum supports of binary codes of length 32](https://github.com/Ranbaixin/three-weight-code-involutions/blob/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32/MissedChallenge.lean) · [`a698599030e5`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/a698599030e59dee7168becbcb9f56ae8c2a66da/results/missed32) | Additional computation |
| [rebuild32](rebuild32/incidence.py) | [Reconstructing binary codes of length 32 from their minimum supports](https://github.com/Ranbaixin/three-weight-code-involutions/blob/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32/RecoveryChallenge.lean) · [`db890ac47b84`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32) | [Identical source](https://github.com/Ranbaixin/three-weight-code-involutions/blob/db890ac47b84a4d1ed8899e8f895e06d86dad8e1/results/rebuild32/incidence.py) |
| [rank32](rank32/masks.py) | [Ranks of weight-twelve spans in subcodes of binary codes of lengths 31 and 32](https://github.com/Ranbaixin/three-weight-code-involutions/blob/25b8b64c79877e19a6fe0eb375bc4f3728d39cf3/results/rank32/RanksChallenge.lean) · [`25b8b64c7987`](https://github.com/Ranbaixin/three-weight-code-involutions/tree/25b8b64c79877e19a6fe0eb375bc4f3728d39cf3/results/rank32) | [Identical source](https://github.com/Ranbaixin/three-weight-code-involutions/blob/25b8b64c79877e19a6fe0eb375bc4f3728d39cf3/results/rank32/masks.py) |

## Inputs and interpretation

* [short31/profiles.txt](short31/profiles.txt) consists of
  [the two weight profiles](https://github.com/Ranbaixin/three-weight-code-involutions/blob/70b018a91c5991613918af09e6b358010a866490/results/short31/ShortChallenge.lean#L211-L217)
  as plain text. The script only reads the integer lists. The three
  generator polynomials singled out in the test correspond to rows
  64–66 of [Tsonka Baicheva's table 4.1.1](https://www.math.bas.bg/IMIdocs/ZRASRB/docs/Tsonka_Baycheva_dmn/Tsonka_Baycheva_Diss.pdf#page=171).
  The script computes their minimum distances from the generated words.
* [rank32/ARGUMENT.md](rank32/ARGUMENT.md) contains the fourteen row-mask
  examples from the [rank project](https://github.com/Ranbaixin/three-weight-code-involutions/tree/25b8b64c79877e19a6fe0eb375bc4f3728d39cf3/results/rank32).
  The script reads the rows and constructs their spans.
* The complement and graph calculations use explicit finite field models.
  The distance and incidence programs check the specified representatives.
  The layer calculation includes one case which fails the extension test.
* [verify_tables.py](verify_tables.py) compares orbit sizes and spectra,
  quotient sizes, graph counts, minimum supports, incidence data and rank
  witnesses across programs. Use [verify.py](verify.py) to include the
  independent byte checks. The expected text is included to make individual
  discrepancies inspectable.

The numerical checks leave the orbit reductions, the exclusion of
unlisted cases and any universal inequalities to the accompanying proofs.
No priority claim is made for the classification or numerical tables.

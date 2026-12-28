# Recomputing the 425 five-step graph witnesses

From the directory containing `graph.py`, run

```sh
python3 -IB graph.py path/to/ShortBinaryCodes --out newdir
```

Use Python 3.10 or newer. Replace the first argument with the directory
`LeanPool/ShortBinaryCodes` in the checkout. Choose a fresh output directory
outside that source directory, with an existing parent. The script uses only
the standard library. It needs neither a Lean build nor network access.

The script computes the witnesses **before opening any source files**. It
then compares the packed integers in order with `Peer32MetricBlock0`,
`85`, `170`, `255` and `340`, and checks the assembly in `Peer32MetricTable`.
A failed comparison exits nonzero before creating the output directory.
Use the top-level `verify.py` to bind the surrounding Lean definitions as well.

## Reproduction choices

* Use the polynomial basis of GF(32) modulo `X^5 + X^2 + 1`. The matching
  permutation `M` sends `(1,2,4,8,16)` to `(1,29,22,17,25)` in bit coordinates
  (`Hyper32Iso.matchPerm`). Construct rotation `R` by multiplication by `X`
  and Frobenius `F` by squaring. Invert the five-by-five evaluation matrix
  over GF(32) to recover linearized polynomial coefficients.
* Start at `M`. At successive steps multiply on the left by `M⁻¹ R^i` or
  `M R^i`, alternating in that order. Visit the preceding representatives
  in discovery order and try `i = 0, …, 30`. Keep the first path per tag
  at each length. Use `Peer32MetricTag.norm` with shifts `r`, then powers
  `b`, both ascending. Choose the first minimizer. A unique minimum sets
  the large-orbit bit. The single-term class is handled separately.
* Keep each tag's first odd-length path. Append zero-rotation pairs to
  reach five steps. Sort by tag. Following `Peer32MetricCert`, the low
  eight five-bit fields are `x,y,z,t,a,b,u,v` in that order. Bit 40 gives
  the size flag and bits 41 onward hold `1024*c2 + 32*c3 + c4`. A coefficient
  digit of 31 means zero.
* Compare the decoded path with the polynomial at all 32 positions. Count
  endpoints independently of the polynomial tags. Apply the 155 right
  multipliers `R^i F^j` to each chart, divide the basis images by the
  first image, and take the least tuple under simultaneous Frobenius.
  Check disjointness, exclusion of the identity class and the 31 rotations
  used for each small row.

## Expected data

`rows.tsv` gives the 425 packed words, their fields and orbit sizes.
Read the word column as decimal text or an arbitrary-precision integer.
Conversion to binary64 changes 67 of the 425 packed words. Five-step
witnesses certify reachability in five steps and need not be shortest paths.
The five layers have `1, 5, 54, 304, 425` representatives. The last table
accounts for `414 × 155 + 11 × 31 = 64,511` distinct normalized endpoints.
`segments.tsv` gives 25 certified intervals and 24 joins, all half-open
in both row index and tag. The last line covers rows `[0,425)` and tags
`[0,32000)`. `summary.json` records counts, SHA256 hashes of the TSV files
and the 13 source files compared (CRLF normalized to LF).

| File | SHA256 |
| --- | --- |
| `rows.tsv` | `14e176e6ea5fc475721ae4865a873cd41bfcf5e4e6bd515fb7f868d3e8ebce4b` |
| `segments.tsv` | `59a7ee5340e61fbae8b400161672d945bbea6673a950739d00096f558bf4c811` |

This is a numerical replay for the current table layout. It also compares
the primitive permutations, their inverses, the basis, interpolation and
lookup tables, and the two size constants. The reader expects the current
declaration syntax. It does not parse arbitrary Lean, generate proof text
or replace the kernel checks establishing the graph interpretation.

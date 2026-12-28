# Replaying the length-32 sample tables

Use Python 3.10 or later with its standard library. Point the script at the
`LeanPool/ShortBinaryCodes` directory from commit
`12d0e6e6caee7d506b85187e1ebe19ccbac0a926`. Keep the original UTF-8 bytes
and LF line endings.

```sh
python3 -IB samples.py path/to/ShortBinaryCodes --out newdir
```

Choose a new directory outside the input tree, under an existing parent.
The script compares all ten cases before creating the directory. It writes
only `newdir/samples.json`, prints the number of cases and the SHA-256 of that
file, and exits with status zero on success. An existing output path or a
failed check gives a nonzero status. No Lean installation, network access or
external packages are needed.

The expected SHA-256 of `samples.json` is
`fd596a7fda70254d7b6c4515aa4d1d1632d8b8257ec3d0d5e0a8be3589d0f91c`.

## How to read the data

Each key in `cases` is a module name. The ten ordered generators in `rows`
are 32-bit hexadecimal words. Coordinate 0 is the least significant bit.
Each of `linear`, `quadratic` and the 32 entries of `mask` is a 256-digit
hexadecimal string with leading zeros preserved. Split a string into four
64-digit groups from the left to compare with the source limbs at offsets
768, 512, 256 and 0. All indices start at zero.

1. The script checks `Sep32Defs.rows3` and `rows5` against the column
   coordinates of `x` and `x^e` in the polynomial basis modulo `X^5 + X^2 + 1`.
   It reads complement choices from `Four32.rep` and adjusts the ten
   noninitial rows as in `Orbit32Defs.row`. For the first five hyperplanes
   it uses `Hyper32Defs.model` and `axis`, checking each local `spec`.
   `Hyper32Sample5.spec` supplies a separate matrix. Its initial zero row
   is omitted by `shifted`.
2. For each consecutive block of five generators, the five bits of index
   `i` select rows to XOR. Entry `i` starts at bit `32*i` of the packed
   table. For table indices `a,b`, the word is the XOR of entry `a` in
   `linear` and entry `b` in `quadratic`. Bit `32*a+b` of `mask[j]` is set
   exactly for a word of weight 20 with zero at coordinate `j`.
3. The script replays `Hit32Defs.tally` on those masks. It also expands
   all 1,024 words directly by column parity and collects the four-subsets
   of the zero positions of each weight-20 word. It compares the two
   decisions on every four-subset. A transversal meets every weight-20
   support. All 32 positions participate, including identically zero ones.

## Frozen comparisons

| Module | Zero positions | Weight 12 | Weight 16 | Weight 20 | Transversals |
|---|---:|---:|---:|---:|---:|
| Hit32Check0 | 0 | 246 | 527 | 250 | 230 |
| Hit32Check1 | 1 | 310 | 527 | 186 | 930 |
| Hit32Check2 | 0 | 246 | 527 | 250 | 305 |
| Hit32Check3 | 1 | 310 | 527 | 186 | 1085 |
| Hyper32Sample0 | 0 | 240 | 542 | 240 | 270 |
| Hyper32Sample1 | 0 | 256 | 510 | 256 | 240 |
| Hyper32Sample2 | 0 | 240 | 542 | 240 | 390 |
| Hyper32Sample3 | 0 | 256 | 510 | 256 | 280 |
| Hyper32Sample4 | 0 | 240 | 542 | 240 | 160 |
| Hyper32Sample5 | 0 | 240 | 542 | 240 | 272 |

The first nine rows follow `Hyper32Values.slot`. The last row belongs to
the boundary comparison with `Hyper32Sample4` and is outside the nine-entry
catalogue. The JSON includes the full nonempty weight bins. Each case has
one zero word, and each `Hyper32Sample` also has one all-ones word.

The script checks all 20 packed tables, 320 masks and ten answers, plus the
six sample profiles and related frequency and score lists. Its final check
binds the 30 selected files in `source_sha256`. The manifest digest
`snapshot_sha256` uses one line per basename in sorted order, with its
lowercase SHA-256, two spaces, the basename including `.lean`, and LF.
Even edits outside the parsed data in those files require a fresh review
of the snapshot pin.

This is a numerical check of the listed representatives. It does not run
Lean, verify proofs, classify arbitrary codes, decide liftability or check
the graph and reconstruction certificates.

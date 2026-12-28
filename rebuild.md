# Rebuild the four-point incidence tables

Run from a checkout containing `LeanPool/ShortBinaryCodes`. Supply the path to `rebuild.py` if it lives elsewhere. Python 3.10 or later is sufficient. The program uses the standard library, reads source files as text and works offline.

~~~sh
python3 -IB rebuild.py LeanPool/ShortBinaryCodes --out q2-data
python3 -IB rebuild.py LeanPool/ShortBinaryCodes --self-test
~~~

Use a new directory outside the source directory, with an existing parent. The first command checks all twenty cases before creating it. The second repeats the checks and runs ten in-memory rejection tests without writing output. A mismatch or an existing output path gives a nonzero exit status.

## Reproducing a case

For `Rebuild32Q2Check32` the suffix denotes exponent 3 and mark 2. The two inputs to the calculation are the parent rows in `Sep32Defs` and the ten column choices in `Mark32Normal.sample`. The packed constants and final answers are read only for comparison.

1. Drop the leading all-one row. Use coordinate 0 as the low bit of each of the ten remaining 32-bit rows. Check the two blocks against the coefficient vectors of x and x^e modulo X^5 + X^2 + 1. Replace column 0 by the selected pair (u,v), with the low bit of u first and the low bit of v in row 5, counting from zero.
2. Form all 32 binary sums in each block of five rows. Entry i occupies bits 32i through 32i+31 of the packed table. For each pair (a,b), XOR entry a of `linear` with entry b of `quadratic`. Check the result against direct evaluation on the column labels using coefficient mask a + 32b.
3. Set bit **32a + b** of coordinate mask j exactly when that word has weight 12 and contains j. This bit address follows `Hit32.cell`. It differs from the coefficient mask in step 2.
4. Examine all 35,960 unordered four-subsets. Count a subset once when the intersection of its four masks has exactly two set bits. Independently count occurrences of each subset inside the weight-12 supports. Compare both multiplicities for every subset.

Check32 has (u,v) = (0,1), 150 weight-12 supports and answer 10,050. The count concerns containment in exactly two supports. It does not count transversals of weight-20 supports.

## Reading the output

| File | Contents |
|---|---|
| `counts.tsv` | Exponent, zero-based mark, inserted pair, number of weight-12 words, missed coordinates and answer per module. |
| `rebuild.json` | The ten rows, two packed tables and 32 coordinate masks per case, all answers, the two rows of `Rebuild32Four.value` and totals. The keys `false` and `true` select exponents 3 and 5. |
| `inputs.sha256` | SHA-256 of each of the 33 files in scope, in file-name order. Its digest is pinned in the script. The script also rejects extra `Rebuild32Q2Check*.lean` modules. Use `verify.py` to check the whole project snapshot. |

Each packed integer is a list of hexadecimal strings, highest 256-bit limb first. Starting from zero, multiply by 2^256 and add each limb in order. The first element of a four-limb list has shift 768. Keep all lower limbs, even zero ones. Zero itself is `["0x0"]`. The parser compares the literal widths, offsets and values with the frozen encoding.

There are 40 tables with 1,280 entries, 640 masks, and 20 answers checked again against the aggregate table. Of the masks, 22 vanish, index 25 of Check54 has three limbs, and the other 617 have four. The tests include changing a packed bit, exchanging two masks while preserving the final count, changing the representative, altering a limb shift and changing either answer location.

This reproduces the finite numeric data for the specified representatives. It writes no Lean code, invokes no proof checker and does not check the general classification, the completeness of the representatives or the isomorphism argument.

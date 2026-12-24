# The joint spectrum of a heavy word and the positive weight-28 frequency in length 42

Let C be binary linear of length 42 and minimum distance at least 20.
Count positions with multiplicity, allowing both repeated and zero
columns. Suppose t = A28 is positive and a word has weight h at least 32.
The heavy word is unique. For dimension k the exact possibilities are

| h | t | k | triples |
|---|---|---|---|
| 32 | 1 to 4 | t+1 to 6 | 14 |
| 33 or 34 | 1 | 2 to 5 | 8 |
| 35 | 1 | 2 to 4 | 3 |
| 36 | 1 | 2 to 6 | 5 |

All endpoints are inclusive. The 14 projected pairs have 1 ≤ t ≤ 4
and t+1 ≤ k ≤ 6. These are existence statements. There is no claim
about t = 0 or the number of equivalence classes.

## Proof and relation to earlier results

The earlier [length-42 bound](https://github.com/Ranbaixin/three-weight-code-involutions/tree/9751004c469015f77bfb67bb945adad39dc65884/results/distance42)
supplies t ≤ 4 and the disjoint missing pairs when t ≥ 2. Its
six-dimensional result does not supply the joint spectrum. Restrict
to the zeros of the heavy word. This gives the upper dimension bounds
by puncturing and packing. For the lower bound, sum weights by columns.
Each column contributes at most half the messages. The t words of
weight 28 and one heavy word therefore give 8t ≤ 2^k + 8. For t from
two through four this implies k ≥ t+1. For t = 1 the two nonzero words
are distinct. Two heavy words would both have weight 32 and would cover
all coordinates. Adding one to a word of weight 28 then leaves at most
two ones on the ten zeros of the other, violating the restricted
distance of four.

For h = 35 let b be the sum of the words of weights 35 and 28.
It has weight 21, and both summands equal one on its 21 zeros. Off
the span of the summands, restriction to these positions has weight
10 or 11. In the even parity kernel all but two restrictions, counted
by messages, have weight ten. Counting ones by columns shows that
2^(k-2) divides 20, whence k ≤ 4.

In `HeavyWitness.lean` the first k rows of eight binary matrices
realize every indicated triple. They were constructed by searching
residual codes and using Walsh inversion. Their finite checks reduce
in the Lean kernel. For the five six-row examples, assign to each nonzero
message x the multiplicity (wt(x)-20)/4 in the dual space. In table
order with increasing t this recovers full-support length-21 multisets
equivalent to entries 27, 25, 11, 1 and 4 of `21_6.rrr` in the
[database of Bouyukliev, Bouyuklieva and Kurz](https://zenodo.org/records/3957236). The comparison
with those data is contextual, outside the Lean targets. We make no
claim of new equivalence classes. See also the
[known six-dimensional classification](https://arxiv.org/abs/2401.00418).

## Checks

The targets in `HeavySpectrum` are `spectrum` with arguments k, t, h,
`projected` and `unique`. With Bash, Git, Python 3, GNU coreutils
and elan installed, run `bash reproduce.sh` in this directory. The
first run downloads the pinned dependencies. The script checks SHA256,
builds both sides, replays all eleven solution modules, audits the roots
and runs the negative tests. Only `HeavyChallenge.lean` contains three
intentional placeholders. No solution module imports it.

The negative tests allow (35,1,5), drop the pairs with t = 4, and reverse the equality of the two heavy words. Each changed type is rejected.

For the separate comparison with Lean, con-ron and NanoDa see
`comparator.json`, `VALIDATION.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

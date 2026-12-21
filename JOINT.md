# Joint Walsh refutations for the last four layers

For the actual `model`, use the order 0,1,2,4,3,5,6,7 on high tags and the low six bits in `NormalForm` order. All sums in this note are ordinary integers unless parity is specified. As in `Lift.sizes`, normalize the high-bit labels by a single translation. Then translate the low bits by an actual point with normalized label zero. The point now at zero may be used in the new layers. Distinctness is preserved. If the constant sign parameter is negative, the first four layers have sizes 2,6,6,6 and the others 6,6,6,10. Otherwise the sizes are 4,4,4,4 and 8,8,8,8.

`Joint.get_prefix` shows that the first four sets are an anchored prefix. They have the stated sizes and no difference equal to a low coordinate unit. At each nonzero frequency z their four Walsh entries occur together in the transform of a row of the eight signs allowed by `model`. At zero all entries are fixed by the sizes. The coefficient of the high-bit character b on a row is denoted by $a_b(z)$. For a fixed prefix the row table retains the **joint** four-tuple of tail entries. Testing each entry separately would discard the coupling.

## A short obstruction

Take a low face $H_d=\{z : z \mathbin{\&} d=d\}$, with at most two set bits in d. For every layer b,

$$16\mid \sum_{z\in H_d} a_b(z).$$

Partition the face into parallel four-flats. Each character contributes either zero or sixteen times a sign on every flat. More generally `Joint.face_sum` handles any affine parametrization from four bits, including singular maps.

Choose a subset w of the 88 pairs formed by a tail layer and one of the 22 faces. For a row r at frequency z define
$$C_w(z,r)=\sum_{(b,d)\in w,\ z\in H_d} r_b.$$
If this is constant modulo 16 on each row domain, but the sum of these 64 constants is nonzero modulo 16, there is no completion. One needs only the 88 bits and the domains to check the obstruction. A row may be split into cases and the test repeated with different witnesses. `Joint.Refutes.sound` establishes these two rules. A multiway split of a finite row is a sequence of binary tests, and an empty domain is contradictory.

## Finding the witness

Choose one base row per frequency. Differences in each tail entry within one domain are divisible by eight. Indeed, for $b$ supported on two bits the character identity $(1-2t_i)(1-2t_j)$ expresses its entry as the sum of two known singleton entries minus the zero-tag entry, plus four times a sum whose parity is fixed by the support. For three bits expand all factors and drop the term divisible by eight. This also follows by direct inspection of the row table.

For each replacement row insert the binary vector of changes in the 88 face sums divided by eight, modulo two. A witness is a linear functional killing the span of the changes but taking value one on the vector of base sums divided by eight. A base sum nonzero modulo eight would already supply a single obstruction. All base sums in this run were divisible by eight. If elimination fails to separate, split a row that has at least two distinct residue patterns. The C++ search checks each leaf directly on the original integers, independently of elimination. It never needs to reconstruct the missing columns or enumerate signs for ambiguous inverse coefficients.

## Evidence and limits

`joint_rows.cpp` computes the first four sets by increasing point indices. Their XORs coincide since each row agrees modulo four across tags, including the zero row. Pairing and energy tests only prefilter the exact joint lookup. There are no extra cross-layer pair budgets or minimum-translate tests. The low sign bit mask is `0xeee1ebe4eed21428` in these coordinates. The earlier inverse program used a different shear. The public ANF is the source of truth.

| First size | Prefixes | Internal splits | Checked leaves | Maximum depth |
|---|---:|---:|---:|---:|
| 2 | 290304 | 0 | 290304 | 0 |
| 4 | 274176 | 30208 | 364800 | 8 |

The first counts agree with the direct search before any of the four tail sets is added. In a second implementation of the elimination experiment, 3072 of the 274176 second-profile prefixes survive the linear span relaxation. Each has four free bits and none of its 16 patterns passes exact row membership. With additional pair budgets and the older shear the figures are 768 of 64128. These are separate computations.

The Lean reduction takes two proofs of `PrefixCheck` as inputs. The 655104 leaves above were checked by C++, with a zero witness rejected in each profile. The finite prefix generator, coverage of its pruning conditions, encoding and all leaf applications remain outside the Lean proof. The independent six-point recovery theorem is optional on this route. No claim of a full Lean maximum follows here.

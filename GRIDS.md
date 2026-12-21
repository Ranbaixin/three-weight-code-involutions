# Reducing the joint column calculation

This extends the conditional reduction in [JOINT](JOINT.md). All coordinates use the model in `NormalForm.lean`, with low bit pairs in increasing order and high labels 0,1,2,4,3,5,6,7. The only object excluded by the finite calculation below is a lift of this one model.

## A table of eight points

Fix a missing block i out of three. Delete this pair of bits from every point of layer 0 and layer $2^i$. Count the resulting pairs $(x,y)$ of two-bit values, with multiplicities. The matrix M of these counts has total 8 in either size profile. A character with zero block i and both other blocks nonzero (a,b) has high frequency precisely $2^i$. At high input t its model sign is $(-1)^{t_i}$, reversed at $(1,1)$ and $(2,2)$. Thus on the allowed support of a signed row the two layer coefficients cancel except at these two frequencies, where they coincide. The mixed transform is supported on just those two entries, with values $4p,4q$. Each parameter is half the corresponding coefficient of layer 0. The coefficient is even by the layer size.

The sign characters satisfy $\chi_1\chi_2=\chi_3$. Summing $(1\pm\chi_1(x)\chi_1(y))(1\pm\chi_2(x)\chi_2(y))$ against M gives $8\pm4p\pm4q\ge 0$, so $|p|+|q|\le2$. Orthogonality gives

$$ M_{ij}-M_{i0}-M_{0j}+M_{00}=p\,i_0 j_0+q\,i_1 j_1 $$

where the subscripts 0 and 1 on the indices denote binary digits. Equivalently, for row sums R and column sums C,

$$ 4M_{ij}=R_i+C_j-2+p\chi_1(i)\chi_1(j)+q\chi_2(i)\chi_2(j). $$

The residue of $R_0$ modulo four fixes that of $C_0$, then all margins since $R_i-R_0\equiv2pi_0+2qi_1$ and likewise for C. Each margin lies between zero and eight. Enumerate three entries and recover the fourth from the total. `GridCover.lean` proves membership of every candidate projection in a list of length 136 using kernel reduction. This bound counts list entries and does not require a uniqueness theorem. `GridCheck.py` instead enumerates the first column, normalizes the other three at their minima, then distributes the remaining multiples of four.

After subtracting the known layer-0 contribution from the table, choose a subset of the four missing values in each cell, of size equal to the residual count. `GridFibre.lean` proves this operation covers the actual layer by injectively encoding a point as its cell together with the missing two bits. Invalid tables may be discarded. Only coverage is needed.

## Changes of coordinates

A translation by any point of the anchored zero layer keeps a point at the origin. Replacing the high input $t_i$ by $t_i+u_i\cdot z_i$ for each i preserves the model since the coefficient of $t_i$ vanishes unless $z_i=0$. It permits an independent two-bit translation of block i on layer $2^i$. Simultaneously permuting blocks and high bits, and exchanging both low coordinates in all blocks at once, preserve the model. These are transformations of a hypothetical lift. They require no automorphism of the code.

`SymRows.lean` proves transport of the assignment, preservation of all prefix conditions and the reduction to minimal rank for any family satisfying `Sym`. For the computational search use lexicographic rank on the four 64-bit masks of point sets. First minimize the mask of the zero layer over the block changes and all choices of origin. Then minimize each singleton layer over its independent translations and compare the resulting triple for the stabilizer of the first mask.

| First size | All anchored prefixes | After independent shifts | After choice of origin | After block changes | Leaves |
|---|---:|---:|---:|---:|---:|
| 2 | 290304 | 4536 | 2268 | 198 | 198 |
| 4 | 274176 | 4284 | 1071 | 105 | 144 |

## Reproduction and remaining work

Run in an isolated directory containing the two programs and `joint.jsonl`. The generator writes a file of the same name, so save the reference first.

```sh
cp joint.jsonl reference.jsonl
c++ -std=c++20 -O3 OrbitCertificates.cpp -o emit
./emit
cmp reference.jsonl joint.jsonl
python3 -IB GridCheck.py
```

The C++ generator enumerates point subsets, filters joint rows and solves the mod-16 tests. The Python checker starts with the ANF, obtains the same 303 keys via the table method, then checks every split and all 342 leaves by direct integer sums. Leaves are four 22-bit masks with face indices in increasing numeric order. Internal nodes give a low frequency and children in lexicographic order of the remaining row entries. A zero witness, a missing key and a duplicate key are rejected.

The explicit enumeration, equality between machine masks and mathematical objects, completeness of the canonical search, and application of all leaf tests to those domains still require formal verification. The results above supply necessary conditions and sound reduction rules. They do not yet prove `NoColumns` or the separate `Coverage` statement in Lean.

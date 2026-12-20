# Independent finite checks for the order-three obstruction

The upper bound in [Maximum.lean](Maximum.lean) uses neither program. [search.py](search.py) and [check.cpp](check.cpp) test an alternative finite-geometric argument. They share the following mathematical reduction.

For a hypothetical dimension-nine example let $D$ and $E$ be as in [the proof](PROOF.md). The fixed dimension is 1 or 3. In $E$ every three-bit block is even. Rotation on this two-dimensional binary space acts as a root of $X^2+X+1$, so it identifies $E$ with a linear code over $\mathbf F_4$ of length 16 and dimension 4 or 3 respectively. Keep each generator column up to nonzero scalar together with its fixed binary coordinate label. Allow the zero column and repeated points. Each binary label occurs in $16/|D|$ blocks.

A nonzero quaternary message has $H$ zero blocks, the number of column occurrences on the associated hyperplane, counting a zero column on every hyperplane. Its binary weight is $32-2H$, hence $H\in\{2,4,6\}$. Adding a nonzero fixed word flips eight blocks. If $b$ of those were zero the resulting weight is $24+4b-2H$, requiring $|H-2b|\leq2$.

## One fixed dimension

Divide the 16 columns into halves $A,B$ by their two labels. For every plane of $\mathrm{PG}(3,4)$ the two counts $a,b$ have the same parity and are at most four. If $a=0$ or 4 then $b=2$.

Each half spans since no plane can hold all eight points. Normalize four independent columns of $A$ to the axes. Python further normalizes an extra column of largest support by permutation and scaling. It enumerates 10,611 presentations. C++ keeps just the axes fixed and enumerates 152,415 presentations. Each independently reduces its presentations by changes of basis to 19 representatives.

For $B$, Python picks two planes on which exactly two occurrences are required. Split the eight occurrences into two groups of four with one hit per plane per group. This can always be done by separating both pairs. If they overlap in a single occurrence, put the common occurrence on one side and the two others on the other side. Complete the groups arbitrarily. Join groups by parity and exact counts on forced planes. C++ splits sorted occurrences in the middle and buckets by parity on 16 planes. Both allow repeats, obtain 930 candidates after parity and forced counts, and find zero satisfying all conditions.

## Three fixed dimensions

In $\mathrm{PG}(2,4)$ each point lies on five lines. For a point of multiplicity $r$ and $z$ zero columns, the sum of the five line counts is $16+4(r+z)\leq30$. Multiplicities are at most three, giving two indicator layers with weights 1 and 2. The first layer has even incidence with every line. Python uses a binary nullspace and 13 orbits of odd supports. C++ enumerates 22-bit masks directly. They find 613,896 multisets satisfying the line counts.

Each label occurs twice. On a line let $h_a$ be the number of hits of label $a$, and $q$ the number of full pairs on the line. Character orthogonality and the seven nonzero label tests give

$$
8(H+2q)=8\sum_a h_a^2=\sum_u\left(\sum_a(-1)^{u\cdot a}h_a\right)^2\leq H^2+28.
$$

This permits no full pair at $H=4$ and at most one at $H=2,6$. Both searches count 11,702,880 possible unlabeled pairings after pruning. Affine relabelings preserve the seven bipartitions up to side exchanges and reordering. Python fixes the first three labels to $0,e_1,e_2$, since any three distinct labels are affinely independent. C++ constructs the distinct tests from all permutations. There are 30 systems of tests. No single system works on every line.

## Reproduction

[replay.sh](replay.sh) compares the Python output byte for byte with [results.json](results.json), then compares both independent summaries and checks the C++ presentation count. In C++ the bit pair $(a,b)$ is rotated to $(b,a+b)$, so testing a binary dot product against both a column and its rotation implements quaternary incidence. The two searches share no lists of representatives or candidate halves. Their coverage argument is mathematical and is independent of the Lean proof of exclusion.

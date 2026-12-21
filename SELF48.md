# A sharp bound for self-complementary binary codes of length 48

The largest dimension of a binary linear code of length 48 containing the all-one vector, with minimum distance at least 20 and all weights divisible by 4, is **9**. No assumption on coordinate symmetries, projectivity or an ambient code is needed. The Lean statement is [maximum_self_complementary_arbitrary](SelfSharp.lean).

## A transfer of dimension spectra

For $0<d\le n$ and $q\mid n$, consider the binary linear codes whose nonzero weights belong to $[d,n-d]$ and are divisible by $q$. Such a code of dimension $k$ exists if and only if a code of dimension $k+1$ exists containing the all-one word and with all nonzero weights at least $d$ and divisible by $q$.

Indeed, the original code cannot contain the all-one word. Adjoining that word increases the dimension by one. The new coset has weights $n-w$, including the weight $n$ complementary to zero. Conversely, on a code containing the all-one word the first-coordinate map has rank one. Its kernel excludes the all-one word. Both a nonzero member of this kernel and its complement are nonzero words in the ambient code, giving both required inequalities. The construction proves equivalence of the two existence questions. The codes themselves need not be inverse images under a canonical bijection.

[ComplementTransfer.lean](ComplementTransfer.lean) proves both the dimension equivalence and transfer of the sharp maximum. At $(n,d,q)=(48,20,4)$ the interval of multiples is exactly $\{20,24,28\}$. The [previous sharp bound](LEAN48.md) of eight therefore gives nine, including attainment.

## Scope and reproduction

The [first version of the preprint](preprint/codes48-v1.pdf) already states this consequence. The new result here is a kernel-checked proof using the unrestricted dimension theorem. The direct [comparison](sharp-comparator.json) concerns the application, with independent assumptions in [SharpChallenge.lean](SharpChallenge.lean). The default repository checks refer to earlier results.

With the pinned toolchain and dependencies, run

```sh
python3 -IB replay_self.py --sources-only
lake env python3 -IB replay_self.py --compare
```

The second command builds 114 modules in a new directory and replays them in batches. It checks the four axiom roots, three incorrect statements, and the application against the challenge. It requires the Lean checker, exporter and comparator, con-ron with verified mode and NanoDa. Without `--compare` the final comparison is skipped. See [the axiom manifest](self-axioms.json) and [the source manifest](self-sha256.json).

# Farthest cosets of punctured binary simplex codes

Fix a binary linear code $C$ of dimension $r\ge 15$ in a given finite set of coordinates. Assume its coordinate maps, restricted to $C$, are nonzero and pairwise distinct. Write $N=2^r$, and suppose the length is $N-k$ with $1\le k\le r$. Put $q=N/2-k$ and $Q=N/4$.

The covering radius is $q$. Exactly $m$ cosets have minimum weight $q$, and exactly $Nm$ words are at distance $q$ from $C$. These are counts in fixed coordinates. No quotient by permutations is taken.

* For $k<r$ we have $m=1$.
* For $k=r$ let $T$ be the $r-1$ missing **nonzero** elements of the dual space of $C$. If they are linearly independent then $m=1+5Q$.
* If $k=r$, the span of $T$ has dimension $r-2$ and the sum of $T$ vanishes, then $m=1+3Q^2$.
* In every other case $m=1$.

At $k=r$ all three values occur as the deleted set varies within any one space of the given dimension. Each individual code has a single count. For example, at $r=15$ the length is 32753, the radius is 16369 and the three counts are 1, 40961 and 201326593. The bound 15 is sufficient. This work makes no assertion that it is best possible.

## Reading the statements

[Solution.lean](Solution.lean) exposes two results.

1. `PuncturedSimplex.exact_counts` is intrinsic. The two inequalities give an upper bound for every received word and a witness for equality. A farthest word is at distance at least $q$ from every member of $C$. The image of these words under $y\mapsto\{w:w-y\in C\}$ counts cosets only once.
2. `PuncturedSimplex.check_spectrum` gives the if and only if for the three counts. Given a finite binary vector space $V$ of dimension $r$, remove zero and a set $T$ of $r-1$ nonzero points. On the remaining coordinates take the evaluations of all linear forms on $V$. The definition `from_words` expands the count for this code. The columns span since the remaining $N-r$ points outnumber the elements of a proper subspace.

[Challenge.lean](Challenge.lean) specifies both results. It imports only Mathlib. The statement file defines the finite indexing of linear functionals explicitly. Its two holes mark the independent comparison targets. No solution file imports it. The definitions governing the statements are open for comparison. See [SimplexFifteenProjective.lean](SimplexFifteenProjective.lean) for the transfer from arbitrary projective codes and [SimplexCosetSpectrum.lean](SimplexCosetSpectrum.lean) for the three constructions.

## Why there are only three counts

Use the evaluation model with $k-1$ punctures. Write $X=V\setminus(\{0\}\cup T)$ and $c_a=(a(x))_{x\in X}$. A nonzero evaluation has weight at least $q+1$. For a word $y$ at distance at least $q$ from the code, define $d(0)=k$, set $d=0$ on $T$ and put $d(x)=-(-1)^{y(x)}$ on $X$. Each unnormalised Walsh coefficient $A(b)$ equals twice the excess of the distance from $y$ to $c_b$ over $q$. Thus all coefficients are nonnegative.

Choose $a$ maximising $A$, put $M=A(a)$ and let $F$ be the coordinates where $y$ agrees with $c_a$. Then $M=N-2f$ with $f=|F|$. In particular $y$ is the complement of $c_a$ with $f$ positions changed.

### Concentration

The first two power sums of $A$ are $Nk$ and $N(N-k+k^2)$, giving $rM\ge N$. The pointwise identity $d^3=d+(k^3-k)\mathbf{1}_{\{0\}}$ determines the triple convolution at $a$. Counting just the nonnegative contributions with one or more indices equal to $a$ gives

$$
3MN(N-k+k^2)-2M^3\le N^2(M+k^3-k).
$$

Consequently $2M(N^2-M^2)<N^2r^3$. The two estimates $3r^4<5N$ and $9r^6<3200N$ hold at 15 and persist by induction. If $M\le N/3$, use $rM\ge N$ and $6(N^2-M^2)\ge5N^2$ to contradict the first estimate. For $N/3<M\le 9N/10$ the left side exceeds $19N^3/150$, while $9r^3<N$. Thus $M>9N/10$, giving $20f<3r^3$ and $f^2<8N$. The arithmetic is in [SimplexFifteenPeak.lean](SimplexFifteenPeak.lean).

For a subspace $U$, sum $A(a+b)$ over $b$ vanishing on $U$. Orthogonality and the contribution $M$ imply

$$
2f|U|\ge N(2|U\cap F|+|U\cap T|-k+1).
$$

Let $j=\lfloor r/2\rfloor+1$. If $f\ge j$, any subset of at most $j$ changes whose rank is at least $u$ below its size extends to $j$ changes with that same lower bound on the deficiency. Take their span for $U$. Since $(2j+1-r)^2N\ge2\cdot 2^{2j}$, this gives $2f^2\ge4^uN$.

* Start with $u=0$, so $f\ge128$. There are more than $N$ triples of changed positions, hence two have the same sum. Their symmetric difference gives one dependence on at most six positions. Taking $u=1$ yields $f^2\ge2N$.
* The singletons and pairs now give more than $N$ choices. Another collision yields a dependent set $S$ of size at most four. Fix $z\in S$. Take the sums of pairs outside $S$, once with offset zero and once with offset $z$. There are at least $(f-4)(f-5)>N$ choices. A collision uses different pairs because $z\ne0$. The resulting dependence involves at least one position outside $S$.
* Together these last two dependences use at most eight positions, and $j\ge8$. Taking $u=2$ contradicts $f^2<8N$.

For $0<f<j$, span the changed positions and $\max(0,k-2f)$ punctures. The span has dimension at most $r-f$, so the same inequality gives $2f\ge2^f$. This leaves only $f=1,2$. When $k<r$, these two cases give dimension at most $r-f-1$ and are impossible. See [SimplexFifteenTrace.lean](SimplexFifteenTrace.lean) and [SimplexFifteenExclude.lean](SimplexFifteenExclude.lean).

### Counting the cosets

For nonzero $b$, let $t_b$ and $f_b$ count the points in $T$ and $F$ on which $b$ takes value one. The distance to $c_{a+b}$ is $q+t_b+2f_b-f$. A nonzero $b$ can annihilate $F$ and $\max(0,|T|-f)$ punctures since together they have size less than $r$. Then $t_b\le f$, proving the upper bound on the radius. The all-one word attains it.

At $k=r$ a singleton is allowed precisely when it completes $T$ to a spanning set. For a pair with span $W$, the restriction of $W^\perp$ to $T$ must be injective with image containing no word of weight one. The image has codimension one, so it must be the even-weight hyperplane. Equivalently $H+W=V$ and $\sigma\in W$, where $H$ is the span of $T$ and $\sigma$ its sum.

The proof in [SimplexFlipGeometry.lean](SimplexFlipGeometry.lean) obtains the parity condition directly. Assuming the pair is allowed, take any two points of $T$. The other punctures together with $F$ number at most $r-1$, so some nonzero form vanishes there. Its restriction to $T$ must be nonzero at both chosen points by the pair condition (`flip_pair_support`). If an odd restriction existed, choose one of smallest support. Adding a restriction supported on two of its nonzero positions would give a smaller odd support. This proves $\sigma\in W$ (`flip_pair_sum`). Conversely, if $H+W=V$ and $\sigma\in W$, each nonzero form vanishing on $W$ has a nonempty even support on $T$ and hence satisfies the pair condition.

If $H$ has codimension one, independence makes $\sigma$ a nonzero retained point of $H$. There are $2Q$ valid singletons outside $H$, $2Q$ pairs joining those points to $\sigma$ and $Q$ pairs of the form $\{x,x+\sigma\}$ outside $H$. In codimension two we need $\sigma=0$ because $H\cap W=0$. Choosing two different nonzero cosets of $H$ and one point in each gives $3Q^2$ pairs. In larger codimension there are no admissible singletons or pairs.

Include the empty set of changes in each count. Different permitted sets yield different cosets since their symmetric difference has size at most four, below the minimum distance. To see all three values, take $r-1$ independent punctures, or take $r-2$ basis vectors together with their sum, or use those same vectors together with the sum of all but one of them.

## Reproduction

Use Lean 4.35.0 and the revision of Mathlib in [lake-manifest.json](lake-manifest.json). From the project subdirectory in a fresh checkout with Python 3.10 or later and the Lean toolchain installed, run

```sh
sha256sum --strict -c SHA256SUMS
lake exe cache get
lake env python3 -I reproduce.py
```

The dependency download uses the network. The script itself checks the file hashes, compiles the proof modules with one thread and warnings as errors, replays them with leanchecker, audits the two targets and their two source theorems, and tries 13 pairs of original and altered signatures. Each altered signature must fail on the specified application. This tests the match with the statement. A mismatch does not prove the altered sentence false. To build the library separately, run `lake build Solution`.

The [Comparator specification](comparator.json) gives the two targets and permits only `propext`, `Classical.choice` and `Quot.sound`. The formal argument uses no external enumeration.

## Context and credit

The unpunctured case and the change in radius on deleting one column are classical. See G. D. Cohen, M. G. Karpovsky, H. F. Mattson, Jr. and J. R. Schatz, [Covering Radius—Survey and Recent Results](https://sites.bu.edu/mark/files/2018/02/78-covering-radius.pdf#page=3), IEEE Transactions on Information Theory 31 (1985), p. 330, after Lemma 1. The abstract of T. Helleseth and H. F. Mattson, Jr., [On the cosets of the simplex code](https://www.sciencedirect.com/science/article/pii/0012365X85900251), Discrete Mathematics 56 (1985), also states uniqueness for the full simplex code. The results here classify farthest cosets after deleting up to $r-1$ positions, with explicit counts for the three possibilities at the endpoint. This repository supplies a proof for the stated range and counts. Novelty is unknown. Neither reference supplies an assumption for the formal proof.

Ranbaixin maintains this [MIT-licensed](LICENSE) software. OpenAI Codex developed the Lean proofs and the verification material, prepared this edition and performed separate reviews of the mathematics and the source mapping. The wider project previously used DeepSeek and MiMo for exploration and checks. No external model output serves as an axiom. Mathlib and Lean are external dependencies with their own licenses.


## Relation to the earlier edition

The [mathematical note](https://github.com/Ranbaixin/three-weight-code-involutions/blob/70fca29421f52ee555c1182f27f834a3fc81eaaf/README.md) and the Lean development were written together. This submission adapts the [same software](https://github.com/Ranbaixin/three-weight-code-involutions/tree/70fca29421f52ee555c1182f27f834a3fc81eaaf). It retains the 43 proof modules and states the indexing of linear forms directly in the challenge and the solution. This change makes the two modules separately checkable against the same mathematical definitions. It does not change either result.

The solution uses [lean-toolchain](lean-toolchain) and the dependencies pinned in [lake-manifest.json](lake-manifest.json). The permitted axioms are exactly the ones used by each root. OpenAI Codex sessions carried out the reviews listed in [formalization.yaml](formalization.yaml). Ranbaixin is the responsible maintainer. No human mathematical review or journal peer review is claimed.

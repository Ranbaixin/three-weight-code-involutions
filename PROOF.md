# A sharp bound for length 48 under a common cycle length

Let $C\leq\mathbf F_2^{48}$ have all nonzero weights in $\{20,24,28\}$. Assume a coordinate permutation preserving $C$ has the same cycle length $m>1$ on every position. Then $\dim C\leq8$. Equality holds even with distinct nonzero columns and all three weights present. The upper bound allows repeated and zero columns.

The proof below works on binary words throughout. Its two exclusions of cycle type $3^{16}$ use sign sums. The separate [finite searches](SEARCH.md) provide a second way of testing the result.

## 1. Moments and the reduction to order three

Put $k=\dim C$, $A(x)=48-2\,\mathrm{wt}(x)$ and let $z$ count the zero coordinate functionals. Let $T$ count ordered triples of positions for which the three functionals sum to zero. Expanding the character sum $A(x)=\sum_i(-1)^{x_i}$ gives $\sum_x A(x)=2^kz$ and $\sum_x A(x)^3=2^kT$. For nonzero words $A^3=64A$. The contribution at zero gives

$$
2^k(T-64z)=107520=2^{10}\cdot105.
$$

For each third position, interchange the first two. The diagonal contributes 48 if the third functional is zero and zero otherwise. The count per third position is even, so $k\leq9$. At $k=9$ we have $T-64z=210$. A fixed-point-free involution pairs the third positions with equal even counts, forcing $4\mid T$, a contradiction. An even common cycle length would give just such an involution by taking the half-period power. Since $m\mid48$, the only remaining possibility is $m=3$. See [Reduction.lean](Reduction.lean) and [Cycles.lean](Cycles.lean).

Take $k=9$ and a permutation $p$ of type $3^{16}$, also writing $p$ for its action on the code. Put $D=C^p$, $N=|D|$, $L=1+p+p^2$, $E=\ker L$. The map $L$ takes values in $D$ and is the identity on $D$, hence $C=D\oplus E$. Every nonzero word in $D$ has weight divisible by three, hence 24. For every binary functional $\lambda$ on $D$,

$$
\sum_{d\in D}(-1)^{\lambda(d)} A(d)=48
=N\cdot\#\{i : d_i=\lambda(d)\text{ for all }d\in D\}.
$$

Thus $N\mid48$. The other $512-N$ words lie in orbits of length three. It follows that $N=2$ or $8$.

## 2. Weight signs

Write $F(x)=(-1)^{\mathrm{wt}(x)/4}$ and let $t$ count unordered pairs of distinct positions with identical coordinate functionals. The second moment gives $\sum_x A(x)^2=512(48+2t)$. On the other hand $A^2=32-32F+2304\,1_{\{0\}}$. Thus

$$
B=\sum_{x\in C} F(x)=-184-32t,\qquad t\geq0. \tag{1}
$$

For any sign $g$, write $\Delta_u g(x)=g(x)g(x+u)$. A character is a multiplicative sign on an additive group. We call a sign quadratic if every derivative is a constant times a character, and cubic if every derivative is quadratic. These degree bounds include lower degrees. The weight addition formula shows that all pairwise support intersections have even size and

$$
F(u)\Delta_uF(x)=(-1)^{|\mathrm{supp}(x)\cap\mathrm{supp}(u)|/2}.
$$

Differentiating again in direction $v$ leaves, up to a constant, the character given by parity of the triple intersection of $u,v,x$. This proves cubicity, including on affine translates of subspaces. See [Quadratic.lean](Quadratic.lean).

For a sign on a finite binary space $V$, put $W(g)=\sum_x g(x)$ and $R_g(u)=\sum_x\Delta_u g(x)$. Changing variables gives $W(g)^2=\sum_u R_g(u)$. For a quadratic sign $g$, each $R_g(u)$ is zero or $\pm |V|$ by character cancellation. If $g$ has a subspace of periods $H$, the autocorrelation is constant on its cosets, giving

$$
|V|\,|H|\mid W(g)^2. \tag{2}
$$

Also $2W(g)\leq |V|$ for a nonconstant quadratic sign. Choose $u$ with $g(u)\ne g(0)$ so that $\Delta_u g(x)=-\chi(x)$ for a character $\chi$. Sum $g(x)+g(x+u)\leq1-\chi(x)$.

## 3. Eight fixed words

For $d\in D$ let $q_d=\Delta_dF$. Then $q_d=1$ on $D$. For $e\in D$ the derivative $\Delta_e q_d$ is a character trivial on $D$ and invariant under $p$. Its value at $x$ therefore equals its value at $Lx$, hence is 1. In particular $D$ consists of periods of $q_d$ and $d\mapsto q_d(x)$ is a character on $D$.

A coset outside $D$ cannot have $F$ identically positive. Otherwise all eight words have weight 24. Summing $A$ over the coset $x+D$ leaves only positions whose coordinate label on $D$ is zero. There are six such positions by the label count. Exactly three of these bits of $x$ would have to be nonzero. They form two coordinate triples, and $Lx$ vanishes there, so each triple has even parity. This is impossible.

For fixed $x$, summing the character $q_d(x)$ over $d$ gives zero or eight. In the latter case the coset sign is constant, positive precisely for $D$. Consequently

$$
\sum_{d\in D}F(x+d)=16\,1_D(x)-\sum_{d\in D}q_d(x).
$$

Write $s_d=\#\{x:q_d(x)=-1\}$. Summing over $x$ and using (1) yields

$$
\sum_{d\in D}s_d=1248-128t. \tag{3}
$$

By (2), $4096\mid(512-2s_d)^2$, hence $32\mid s_d$. The negative set has only three-element orbits, so $3\mid s_d$. For $s_d>0$, the nonconstant quadratic bound gives $s_d\geq128$, hence $s_d\geq192$. Seven positive sizes would sum to at least 1344. If some nonzero $u\in D$ gives $s_u=0$, then $q_{d+u}=q_d$ for all $d$, so the total is divisible by 64, contradicting (3). This excludes $N=8$. See [Fixed.lean](Fixed.lean) and [ExcludeEight.lean](ExcludeEight.lean).

## 4. Two fixed words

Write $D=\{0,d\}$. On $E$ of size 256 consider the two invariant cubic signs $F(x)$ and $F(x+d)$. Both take value 1 at zero, and their product is quadratic. We first prove a gap in the possible numbers of positive values for either sign. See [Correlation.lean](Correlation.lean).

Let $g$ denote either sign, $P=\{x:g(x)=1\}$ and $n=|P|$. On $E$ we have $p^2u=u+pu$. If $g(u)=-1$, the four-factor product

$$
h(x)=g(x)g(x+u)g(x+pu)g(x+u+pu)
$$

is invariant under $p$ and equals $-1$ at zero. Cubicity gives $h(x)=-\chi(x)$ for a character. Invariance forces $\chi$ trivial since $\chi(p^2x)=\chi(x+px)=\chi(x)^2$. Thus translating $\Delta_u g$ by $pu$ reverses its sign and $R_g(u)=0$. Expanding this correlation gives

$$
|P\cap(P+u)|=n-64\qquad(u\notin P). \tag{4}
$$

In particular $n\geq64$. Every $\Delta_u g$ with $u\ne0$ is quadratic with period $u$. By (2), $512\mid R_g(u)^2$, so $32\mid R_g(u)$. This holds at zero as well. Hence $32\mid W(g)^2$ and $8\mid W(g)=2n-256$. Also $3\mid256-n$ by the free orbits on the negative set. For $n\leq82$ the only possibilities are 64 and 76.

Let $H$ be the group of periods of $g$. Its size divides both 256 and $n$. For $u\in P\setminus H$, $\Delta_u g$ is nonconstant and quadratic, so $R_g(u)\leq128$. On $H$ the correlation is 256, and it vanishes outside $P$. Therefore

$$
(2n-256)^2\leq128(n+|H|).
$$

For $n=76$ the left side is 10816 while $|H|\leq4$ gives at most 10240 on the right. Thus $n\leq82$ forces $n=64$. By (4) two elements of $P$ can never sum to a point outside $P$, so $P$ is a subspace.

Now the two positive counts sum to $164-16t$ by (1). Choose $g$ with the smaller count, at most 82, and call the other sign $f$. We have just shown that $W(g)=-128$ and $P$ is a subspace of size 64. The product $gf$ is quadratic, so (2) gives $16\mid W(gf)$ on $E$ and $8\mid\sum_{x\in P} f(x)$ on $P$, where $g=1$. Since

$$
W(gf)=2\sum_{x\in P}f(x)-W(f),
$$

both $W(f)$ and $W(g)$ are divisible by 16. Their sum in (1) is congruent to 8 modulo 16. This excludes $N=2$ and finishes the upper bound. See [ExcludeTwo.lean](ExcludeTwo.lean) and [Maximum.lean](Maximum.lean).

## 5. Attainment and the self-complementary variant

[Witness.lean](Witness.lean) gives an eight-row generator. Rotating every triple acts on messages by fixing the first two bits and mapping each remaining pair $(a,b)$ to $(b,a+b)$. The kernel checks all message weights and the rotation action. [Projective.lean](Projective.lean) verifies that the columns are distinct, that the code has full support and that all three weights occur. Direct binary enumeration gives $1+75z^{20}+99z^{24}+81z^{28}$.

For a doubly even binary code of length 48 containing the all-one word, with minimum distance at least 20 and an automorphism of type $3^{16}$, take parity on any single coordinate triple. This invariant functional is 1 on the all-one word. Its kernel has codimension one. Every nonzero word in the kernel has weight at most 28 because its complement is nonzero. Thus the kernel satisfies the upper bound, even if it has zero columns. Conversely adjoining the all-one word to our eight-dimensional example preserves the rotation and gives minimum distance at least 20. The sharp dimension for this second class is **9**. See [SelfComplementary.lean](SelfComplementary.lean).

# Repeated columns can be excluded without a catalogue

This is the main proof replacing the computations in sections 1–2 of [the dimension bound](ALL-COLUMNS.md). The reduction **from arbitrary columns to projective columns** in this note uses no computed classification or enumerator. The separate projective exclusion still uses finite computations.

Use the notation $W,W(0)=-184-32t,W(v)=72-32m(v)$ from that note. Here $W$ is the unnormalized Walsh transform of the sign $F$ on nine bits. Its positive set is the support of a Boolean polynomial of degree at most three. All vector sums below are binary. We prove $t=0$.

## Two small facts on cubic signs

For a sign $G$ on $d$ bits let $S=\sum G$ and $R(u)=\sum_xG(x)G(x+u)$. Thus $\sum_u R(u)=S^2$. Each derivative is quadratic. A quadratic sign with polar rank $r$ has sum zero or $\pm 2^{d-r/2}$, by squaring its sum and using character orthogonality on the radical. The ranks are even. If
$$
S^2>2^d+(2^d-1)2^{d-2},
$$
some nonzero derivative has sum greater than $2^{d-2}$. In rank zero it is constant positive, so the sign is independent of one bit. In rank two the derivative has mean $1/2$. Writing the direction as the first bit $x$, the derivative exponent is independent of $x$. By affine coordinates on the other bits it is $ab$ (complete the product of two linear forms, using the positive mean to fix the constant). The positive indicator of $G$ is therefore
$$
x ab+p(a,b,y),\quad |y|=d-3.
$$
In the sum over $x$, the slice $ab=1$ cancels. The other three slices contribute twice their sign sums. Their indicators have the same degree-three part in $y$.

On five bits a degree-three indicator has even weight and the xor of its support is zero. Indeed both it and its product with any coordinate have degree below five, so their sums vanish modulo two. Weight two is impossible and a support of size four is an affine plane. A cubic with such a support cannot have the same cubic part as one of weight six. To see this, change coordinates to give the first support by three fixed bits. The second polynomial has cubic part $y_1y_2y_3$. If it contains the term $y_4y_5$, each of eight slices with the first three bits fixed has odd weight. Otherwise, a nonzero affine coefficient of $y_4$ or $y_5$ makes at least four slices have weight two. If both coefficients vanish, the total is divisible by four. All three alternatives exclude six.

**Fact 1.** On eight bits, $S\equiv8\bmod16$ implies $|S|<136$. Otherwise reverse the sign if needed and take $S\le-136$. The preceding large-bias test applies. A free bit gives a sum divisible by 16, since every seven-bit cubic sign sum is divisible by eight. For the latter observation expand the product of $1-2M$ over the exponent monomials. One or two selected terms cover at most three or six variables, respectively, and three or more supply the factor eight. In the rank-two case, if the common cubic part vanishes the three five-bit quadratic sums are each divisible by eight. Otherwise their magnitudes are at most 24 by the preceding support bound applied to either sign. They are multiples of four and must sum to $-68$ by the residue and size. The only magnitudes are $24,24,20$, all with negative sign. This requires both positive weights four and six with the same cubic part, a contradiction.

**Fact 2.** Let $d=8$, $S=-144$, and suppose the positive set affinely spans. Then in affine coordinates $G=-g(X)g(Y)$ with $X,Y$ triples and $g(z)=1-2\,1_{\{z=0\}}$. The remaining bits are free.

Indeed $S/2^d=-9/16$ and the large-bias test holds for $d=8,7,6$. A free coordinate can be removed while preserving the span condition and normalized sum. We cannot descend to dimension five because its positive weight would be seven. Thus use the rank-two form above at dimension $d\ge6$. The three normalized slice sums total $-9/4$. For quadratic slices on $k=d-3\le5$ bits the possible values lie in $\{0,\pm1/4,\pm1/2,\pm1\}$. Only $-1,-1,-1/4$ can give this total. Two empty slices leave the support over at most two points in the $(a,b)$ plane, violating affine span.

For nonzero cubic part each slice has positive weight at least $2^{k-3}$ for $k=3,4,5$. The bounds follow respectively from nonemptiness, parity, and the five-bit argument. All must attain equality. The three supports are affine flats of codimension three (points, pairs, or planes). Their directions coincide, since for an indicator that is a product of three independent affine forms, the radical of its top alternating three-form is the common kernel of their linear parts. Translate $y$ by an affine function of $(a,b)$ to align the flats, prescribing translations separately at $00,01,10$. Subtract their common indicator $h(y)$ from the new $p$. The result vanishes on these three slices, so equals $ab\ell(y)$ with $\ell$ affine by degree. Replacing $x$ by $x+\ell(y)$ gives $xab+h(y)$. The two disjoint triple indicators give the asserted sign after translating bits.

## The difference multiplicities

For nonzero $v$ the slice $v(x)=0$ has sum
$$
(W(0)+W(v))/2=-56-16(t+m(v)).
$$
By Fact 1, $t+m(v)\le4$. Since $164-16t\ge0$ we have $t\le10$ and $\sum_{v\ne0}m(v)=1128-t>2\cdot511$. Thus some $m(v)\ge3$, giving $t\le1$.

Suppose $t=1$. Let $Z=\{v\ne0:m(v)=0\}$ and $a=|Z|$. Counting 511 frequencies, 1127 pairs and using $\sum_vW(v)^2=512^2$ gives multiplicities
$$
(a,63-3a,280+3a,168-a)
$$
for $m=0,1,2,3$. Here $\sum_{v\ne0}m(v)^2=2695$ follows by expanding the squares of $72-32m(v)$. In particular $a\le21$. For $R$ of the original sign on nine bits, $\sum R=W(0)^2$ and $\sum R^2=512^{-1}\sum W^4$. Since no quadratic sign sum is strictly between 64 and 128, substitution gives
$$
0\le\sum_{u\ne0}(R(u)-64)(R(u)-128)=36864(a-7).
$$
Explicitly the fourth moment contribution before subtracting the zero derivative is
$$
\frac{216^4+a72^4+(63-3a)40^4+(280+3a)8^4+(168-a)24^4}{512}.
$$
Subtract $512^2+192(216^2-512)$ and add $8192\cdot511$ to obtain the displayed expression. Thus $Z$ is nonempty.

Fix $v\in Z$. The slice $H=\{x:v(x)=1\}$ has sum $-144$. For a frequency $w$ nonzero modulo $v$ the transform there, with character restricted from $V$, is $(W(w)-W(w+v))/2$, of magnitude at most 48. The 56 positive points must affinely span, since otherwise a nonconstant character is constant on them, giving magnitude 112. Apply Fact 2. Extend the affine coordinates on $H$ to linear coordinates on $V$ using $v$ for constant terms. The two triples of coordinate forms give independent three-dimensional spaces $U,B$ in $V^*$ independent also of $v$. Exactly 14 nonconstant frequencies on $H$ have magnitude 48. Choosing their representatives in $U^*\cup B^*$ (a star here means remove zero) gives **positive** 48 by the product formula, since each block transform has constant term 6 and nonconstant terms $-2$. Therefore each such $w$ has $m(w)=0,m(w+v)=3$, and these are all the elements of $Z$ with this property. The other representative reverses the sign.

Every element of $Z$ consequently has exactly 14 neighbours in $Z$ with sum of multiplicity three. Each $u\in U^*$ has six additional elements of $U^*$ whose sums with $u$ belong to $U^*$, so $a\ge21$. Equality holds. Every member of either block has multiplicity-three sums with all points of $Z$ outside its block. Let $C^*$ denote the remaining seven elements. For a fixed $u\in U^*$ its 14 neighbours are exactly $B^*\cup C^*$. By the slice argument this set is a union of two disjoint punctured three-spaces. The space $B$ lies in their union after adjoining zero. A vector space cannot be covered by two proper subspaces, since adding a vector exclusive to each would produce a vector in neither. Thus one space is $B$ and the other has nonzero part $C^*$. The three spaces are in direct sum, since a sum from two initial blocks cannot be in $Z$.

At $a=21$ the counts are $(21,0,343,147)$. There are $3\cdot49=147$ two-block frequencies, exhausting multiplicity three. All three-block frequencies have multiplicity two. The full transform is therefore $-216,72,-24,8$ according to the number of nonzero blocks. Walsh inversion gives $F=-g(X)g(Y)g(Z')$ on three triples. The [two-block projection contradiction](ALL-COLUMNS.md) now excludes the double column.

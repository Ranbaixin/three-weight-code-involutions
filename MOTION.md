# Motion and the fixed code of a binary three-weight code

This note accompanies [the sharp common-cycle bound](PROOF.md). Here the permutation may have cycles of different lengths, including fixed positions.

**Proposition.** Let $C$ be a binary linear code of length 48 with allowed nonzero weights $20,24,28$. Let $p$ preserve $C$, put $K=C^p$, $m=|K|$ and let $s$ be the number of moved positions. Then
$$
40(|C|-m)\le s|C|,\qquad m(s-8)\le2304.
$$
Consequently if $\dim C=9$, either $p$ fixes every word or $\dim K\le6$ and $s\ge35$. Repeated columns can allow a nonidentity permutation to fix every word. No assumption of projectivity or full support is made.

**Proof.** For a word $x$ define $A(x)=48-2\mathrm{wt}(x)$ and $F(x)=(-1)^{\mathrm{wt}(x)/4}$. Sum $A(x+p^*x)$ over $C$. Each unmoved coordinate contributes $|C|$ and each other coordinate contributes either zero or $|C|$ by orthogonality. The argument vanishes precisely on $K$, and everywhere else $A\le8$. This gives $(48-s)|C|\le48m+8(|C|-m)$.

We record a reusable fact about signs $g$ on a finite abelian group of size $m$, normalized at zero and with quadratic multiplicative differences. Then $4\sum g\ge-3m$. If all differences are constant, $g$ is a character. Otherwise take a nonconstant quadratic difference $q(x)=g(x)g(x+u)$. A nonconstant quadratic sign has sum at most $m/2$ by the quadratic estimate in [Correlation](Correlation.lean). Summing $g(x)+g(x+u)\ge-1-q(x)$ proves the claim.

Apply this to $F$ restricted to $K$. The quadratic-difference identity follows from the divisibility of all weights by four, as in [the proof of the common-cycle theorem](PROOF.md). From
$$
A(x)^2=32-32F(x)+2304\,1_{\{x=0\}}
$$
we get $\sum_K A^2\le56m+2304$. Orthogonality counts ordered pairs of coordinate forms agreeing on $K$, with multiplier $m$. The 48 diagonal pairs and the $s$ pairs $(i,p(i))$ from moved positions are distinct. Thus $m(48+s)\le56m+2304$.

For $|C|=512$, the two inequalities would give $20\le s\le17$ at $m=256$ and $30\le s\le26$ at $m=128$. The remaining proper sizes have $m\le64$, giving $s\ge35$. This is a necessary condition. The argument gives no example attaining 35.

**Scope.** The two inequalities apply in every dimension. For a projective code the pointwise exception is the identity. In dimension nine an involution acting nontrivially would need at least 18 transpositions, and the parity theorem rules out 24. The proof of these restrictions is independent of any exhaustive classification. A separate computer-assisted projective exclusion would make the projective dimension-nine case empty.

**Formalization.** [Motion.lean](Motion.lean) proves `ThreeWeight.Bias.cubic_minimum`, `fixed_motion_lower`, `fixed_motion_upper` and `large_motion`. The last theorem is the independent comparison target. See [verification instructions](RESEARCH.md).

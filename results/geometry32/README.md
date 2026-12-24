# Intersections, antipodes and graph symmetries of binary codes of length 32

Use labelled binary linear codes of length 32, dimension eleven and minimum distance at least twelve as vertices. Join two when they meet in dimension ten. The graph is connected and bipartite. On retaining only edges between inequivalent codes, each component is determined by an intrinsic affine space and has 129024 vertices. We prove its distance distribution, characterize the unique vertex at distance seven by the coordinate group and determine the full group of graph symmetries of the component.

The two code types and an edge between them were known. The orbits of the related external flats are also known. We study which labelled codes lie in one component, how they meet and which graph symmetries arise from coordinate permutations. We make no claim of priority.

## Theorems

See [GeometryChallenge.lean](GeometryChallenge.lean) and [GeometrySolution.lean](GeometrySolution.lean).
Only the independent challenge uses placeholders.

- The full intersection graph. `ThreeWeight.Geometry.inhabited_graph`, `ThreeWeight.Geometry.swap_criterion`, `ThreeWeight.Geometry.within_components`, `ThreeWeight.Geometry.connected`, `ThreeWeight.Geometry.bipartite`
- Affine structure and components. `ThreeWeight.Geometry.core_chart`, `ThreeWeight.Geometry.core_size`, `ThreeWeight.Geometry.core_weight`, `ThreeWeight.Geometry.component_core`, `ThreeWeight.Geometry.core_within`, `ThreeWeight.Geometry.part_count`
- Ordered edges, diameter and antipodes. `ThreeWeight.Geometry.arcs`, `ThreeWeight.Geometry.diameter_bound`, `ThreeWeight.Geometry.opposite_vertex`, `ThreeWeight.Geometry.opposite_iff`, `ThreeWeight.Geometry.opposite_across`, `ThreeWeight.Geometry.meet_far`, `ThreeWeight.Geometry.reverse_edge`
- Graph automorphisms and coordinate actions. `ThreeWeight.Geometry.symmetry_count`, `ThreeWeight.Geometry.coordinate_iff`
- Spheres and two-step intersections. `ThreeWeight.Geometry.distance_profile`, `ThreeWeight.Geometry.second_split`, `ThreeWeight.Geometry.unequal_intersections`

## Argument

### Two graphs and their symmetries

A vertex is an eleven-dimensional binary linear subspace of length 32
whose nonzero weights are at least twelve. The positions are labelled.
Write $D^p=\{w\circ p:w\in D\}$, with $pq=p\circ q$. Two *different*
vertices are adjacent if their intersection has dimension ten.
We also call a vertex a parent. Two parents have the same type if a
permutation of the 32 coordinates takes one to the other.

* In the full graph, every vertex has 496 neighbours of the same
  permutation type and 31 of the other type. The full graph is connected
  and bipartite. Its same-type edges are exactly the coordinate swaps.
* Keep only edges between different types. Each component of this
  **cross-type graph** has 129024 vertices and is determined by a
  six-dimensional space of words that can be recovered from any vertex.
  Its distance distribution about any vertex is

  | Distance | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
  | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
  | Vertices | 1 | 31 | 620 | 8215 | 46221 | 56265 | 17670 | 1 |

  Among the 620 vertices at distance two, exactly half share one
  neighbour with the root and half share two. In particular the
  component is not distance regular.
* The unique vertex at distance seven is the only other vertex with
  **the very same permutation group on these positions**. Antipodal
  vertices meet in the six-dimensional space. Taking the antipodes of
  the two ends of a cross-type edge gives vertices at distance five that meet in
  dimension seven.
* Each cross-type component is transitive on ordered edges. Its full
  graph automorphism group has order 19998720. For any symmetry $f$ of
  the cross-type graph and vertex $D$, there exists a coordinate
  permutation $p$ with $f(C)=C^p$ for every $C$ in the component of $D$
  if and only if $D$ and $f(D)$ have the same type. The permutation need
  not be unique. On the standard component all 32 translations act trivially.

The distance and graph automorphism assertions concern cross-type edges
only. In the formalization, an automorphism of one component is extended
by the identity elsewhere. This gives exactly the permutations counted
by the supported-action theorem, since no such edge leaves the component.

### Deriving the edges

Use the proved classification of the parents and their hyperplanes in the
included Lean sources. In the polynomial basis of
$K=\mathbf F_2[t]/(t^5+t^2+1)$ write $D_e$ for the space of functions
$c+a\cdot x+b\cdot x^e$ with arbitrary binary linear forms $a,b$ and a
constant $c$, for $e=3,5$. Their common coordinate group is
$G=K^+\rtimes H$, where $H$ consists of
$h(a,b)=R^aF^b$, $R(x)=tx$, $F(x)=x^2$. The group orders are
$|H|=31\cdot5=155$ and $|G|=4960$. Use $M$ with basis images
$(1,29,22,17,25)$, written as polynomial bit masks.

The source chain starts with `Parent32.forced` in `All32.lean`,
`Sharp32.parent_exhaustion` in `Four32.lean` and
`Sep32.inequivalent` in `Sep32.lean`. The group orders are proved in
`Complete32.lean` and equality on the same positions in
`Aut32GroupCommon.lean`. See `Hyper32Fill.lean` for hyperplane orbits,
`Hyper32Counts.lean` for parent counts and `Peer32Degree.lean` for
the two vertex degrees.

All parents contain the constant one. Of the 1023 hyperplanes containing
it in each parent, 496 have only the original parent, 496 have one further
parent of the same type and 31 have one further parent of the other type.
These numbers follow from the incidence and orbit counts in the included
hyperplane classification. Two different parents sharing such a hyperplane
meet in it, so different choices give distinct neighbours.

Swapping two coordinates fixes the hyperplane on which they agree. The
coordinates differ on some word, and a nonzero change of weight two
cannot be a codeword. Hence a swap gives an edge. Two different pairs
give distinct hyperplanes because the two-column sums are distinct.
This accounts for all 496 same-type edges at the vertex. The common
cut of the two types has a unique parent of each type on the given
positions. Moving this cut to its representative shows that the ordered
edges with types $3,5$ are precisely
$(D_3^p,D_5^{Mp})$ for coordinate permutations $p$.
Indeed $M$ carries the shared hyperplane in $D_5$ to the chosen
one in $D_3$, as shown by `Hyper32.identified` in `Hyper32Iso.lean`.

Transpositions generate the full symmetric group. Hence each type is
connected by swaps, and the displayed edge joins them. The sign of the
chart $p$ is well defined at $D_e^p$ because translations and all
members of the odd-order group $H$ are even. Also $M$ is even. Use
$\operatorname{sgn}(p)$ for the first type and its negative for the
second. Both kinds of edges reverse this sign.

### An intrinsic affine structure

For a vertex $D$ define $A(D)$ to consist of those $w\in D$ for which
every $s\in\operatorname{Aut}(D)$ with $s^2=1$ takes $w$ to $w$ or to
$w+\mathbf1$. This is the set called Core in the comparison statements.
In either standard chart such $s$ are precisely translations, since
the quotient $H$ has odd order. The condition says that the difference
of $w$ in every direction is constant, or equivalently
$w(x+y)=w(x)+w(y)+w(0)$. Thus $A(D_e)$ is the space of affine functions,
of size 64. All nonconstant words in it have weight 16. Conjugating
the permutation group proves covariance under a change of coordinates.

A permutation preserving the affine functions is affine, as is seen by
testing the five coordinate functions. A cross-type edge preserves $A$
because $M$ is linear. For a swap, the two spaces $A$ meet precisely
in the affine words with equal values on the swapped positions. Indeed,
a change of weight two cannot be affine. There are 32 such words.

Conversely let $L$ be the group of $p$ for which $D_3^p$ can be reached
from $D_3$ by cross-type edges. Closure follows by transporting and
reversing walks. It contains $G$ and $M^{-1}GM$ by going through $D_5^M$.
The five products in `Linear.initial` in `Peer32LinearShears.lean` obtain elementary
transvections around a directed five-cycle from $R$ and $M^{-1}RM$.
For distinct $i,j,k$, squaring the product of the transvections
$i\to j$ and $j\to k$ gives $i\to k$. Thus all binary elementary
additions occur. Row reduction and the translations give the entire
affine group. From $D_3^{M^{-1}}$ one more step gives $D_5$.
Consequently equal spaces $A$ characterize the components. On each
side the number of vertices is
\[
 \frac{32\cdot31\cdot30\cdot28\cdot24\cdot16}{4960}=64512.
\]
Translations can always be removed on the left of an affine chart.
We use linear charts for this component below.

### Counting the spheres

For $s=0,1$ put $C_0=D_3$, $C_1=D_5$, $U_0=M$, $U_1=M^{-1}$.
The 31 cross-type neighbours of $C_s^p$ are
\[
 C_{1-s}^{U_s R^a p},\qquad a\in\mathbb Z/31.
\]
These are edges by transport. An equality would force
$U_sR^{a-a'}U_s^{-1}=h(u,v)$ because the left side fixes zero.
Its value at 1 fixes $u$, and the values at 2 and 4 rule out every
nonzero difference for all five $v$. The degree count proves coverage.

Write $W_n$ for the set of endpoints of walks of length exactly $n$
from $D_3$, permitting repeated vertices and edges. The short walks
are recorded modulo the right action of $H$, which fixes the root.
A representative starts with a chart $h(u,v)$. Each step multiplies
the current chart on the left by $U_sR^a$. A final left factor in $H$
does not affect the terminal vertex. A right factor in $H$ moves the
entire walk without changing its initial vertex.

#### Verifying the orbit sizes

For a nontrivial row the checker verifies that its final chart is
\[
 L_c(x)=\sum_{i=0}^4 t^{c_i}x^{2^i}, \qquad c_0=c_1=0.
\]
Here a missing coefficient is recorded by a special symbol, encoded
as 31, and the other exponents are residues modulo 31. Thus the first
two coefficients equal one. Five basis images suffice for comparison.
Coefficients are unique since a nonzero polynomial of degree at most
16 has fewer than 32 roots. Lean uses a checked inverse matrix on the
five Frobenius monomials. In particular $L_c$ is not in $H$.

An overlap of rows forces $L_d=h(a,b)L_c h(u,v)$, since the relevant
maps fix zero. Equating coefficients gives
$d_{b+i+v}=a+2^b c_i+2^{b+i}u$, with indices modulo five and missing
coefficients remaining absent. Put $r=-b-v$. The normalization requires
both $c_r,c_{r+1}$ to be present. Eliminating $a,u$ yields
\[
 d_j=2^b\big(c_{r+j}-c_r+(2^j-1)(c_r-c_{r+1})\big).
\]
The tag is $1024c_2+32c_3+c_4$. Each row certifies that its tag is
minimal under these 25 transformations. Reversing a proposed overlap
gives equality of tags. Distinct rows in the same table have distinct
tags. For a full-size row a tie forces $r=b=0$, and then $v=u=a=0$.
This gives 155 distinct endpoints. For the other nonidentity rows
use only rotations on the right. A tie with $v=0$ again forces
$r=b=0$, so these rows give at least 31. In the short-walk tables
the upper bound of 31 is certified by identities
$L_c F^i=h(x_i,j_i)L_c R^{y_i}$ on the five basis vectors for each
$i$. Indeed $R^aF^i=F^iR^{2^{-i}a}$, so $L_c R^a F^i$ belongs to the
left $H$-coset of $L_c R^{y_i+2^{-i}a}$. The identity row has its own
singleton test.

#### Coverage and exact lengths

For $n<4$, for each row $p$ at step $n$ and each of its 31 outgoing
parameters $a$, the tables supply a row $q$ at step $n+1$ and two
semilinear factors $l,r$ such that
$q=l U_{n\bmod 2}R^a p r$. This checks the transition of every endpoint
represented by $p h$ as well. Thus $31(1+1+5+54)=1891$ transitions
prove exhaustion. Explicit walks give the other inclusion.

| $n$ | Size 1 | Size 31 | Size 155 | $\lvert W_n\rvert$ |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | 0 | 1 |
| 1 | 0 | 1 | 0 | 31 |
| 2 | 1 | 0 | 4 | 621 |
| 3 | 0 | 1 | 53 | 8246 |
| 4 | 1 | 1 | 302 | 46842 |

At step five the 425 certified walks represent at least
$414\cdot155+11\cdot31=64511$ different vertices on the opposite side,
all distinct from $D_5$. In particular these include vertices already
seen at steps one and three. To show that $D_5$ cannot occur, the
first neighbour $D_5^M$ meets $D_5$ in dimension six. The five check
rows of Peer32First vanish on $D_5$ and evaluate to an identity matrix
on the five nonlinear rows of $D_5^M$. The common affine subspace gives
the reverse bound. The same holds for every first neighbour by $H$.
An edge can increase the dimension of intersection with $D_5$ by at
most one. The remaining number of steps must be even and at least five.
Thus at least seven steps are necessary.

Every vertex on the starting side has a neighbour other than $D_5$,
so it is reached in six steps, allowing backtracks. All vertices on the
opposite side are then reached in seven. Bipartiteness and backtracking
give the sphere sizes by subtracting $|W_{n-2}|$ from $|W_n|$ for
$n\ge2$. The type-switching automorphism constructed below takes
$D_3$ to $D_5$ and preserves walk lengths and common-neighbour counts.
Coordinate permutations then give the distribution at every root.
In the four nontrivial two-step orbits, the number of
transitions back into the one-step orbit is one in two orbits and two
in the other two. Each orbit has size 155, giving the asserted split.

### Antipodes

In the five-step certificate, postmultiplication by $R$ changes a
right index $(a,i)$ to $(a+2^i,i)$. This is a different endpoint in
the same family. Thus the only opposite-side vertex fixed by $R$ is
$D_5$. If a vertex has the very same automorphism group as $D_3$, its
intrinsic affine space must agree as well. Indeed all translations
act on its core by constant differences, and both cores have size 64.
An opposite-side vertex with this group is therefore $D_5$. For a
same-side vertex $D_3^p$, the companion $D_5^p$ has the same group,
forcing $D_5^p=D_5$ and thus $D_3^p=D_3$. The two standard codes
intersect exactly in the affine functions, by the rank test in
Peer32Corners. Transport gives all the antipodal claims.

The antipodes of $D_3,D_5^M$ are $D_5,D_3^M$. Their intersection has
dimension seven by the rank upper bound and an additional word outside
the affine functions exhibited in Peer32Corners. Reaching dimension
eleven from seven takes at least four steps, and the two types demand
odd length. The five-step bound applies, so the distance is five.
In particular the antipodal bijection does not take edges to edges.

### Ordered edges and rigidity

In a standard component write vertices as $C_s^p$ with linear $p$,
using one copy of $H\backslash\mathrm{GL}(5,2)$ on each side.
Use the nondegenerate pairing $\operatorname{Tr}(xy)$ and set
$\rho(p)=(p^*)^{-1}$, where $*$ denotes the adjoint. This defines a
group automorphism. On the polynomial basis the listed images give
$M=I+F+F^{-1}$ and $M^{-1}=I+F^2+F^{-2}$ by $F^5=I$ in characteristic
two. The trace is invariant under squaring, so $F^*=F^{-1}$, while
$R^*=R$. Thus $M^*=M$ and $M$ commutes with $F$. Hence
$\rho(R)=R^{-1}$, $\rho(F)=F$ and $\rho(M)=M^{-1}$.
The rule $C_s^p\mapsto C_{1-s}^{\rho(p)}$ is well defined since
$\rho(H)=H$. The identity $\rho(U_sR^ap)=U_{1-s}R^{-a}\rho(p)$
shows that the rule preserves adjacency.
Composing with the coordinate action of $M$ reverses the standard
edge. Together with simultaneous relabelling this gives transitivity
on ordered edges.

It remains to bound the stabilizer of an ordered edge without assuming
that an abstract graph automorphism acts on coordinates. At the standard
edge $D_3,D_5^M$ index the two stars by
\[
 L_j=D_5^{MR^j},\qquad Q_i=D_3^{M^{-1}R^i M}.
\]
The standard edge is $Q_0,L_0$. Checking the 31 outgoing steps for
each $L_j$, with equality tested modulo $H$, gives the following full
list of pairs $(i,j)$ with $ij\ne0$ for which $Q_i,L_j$ are adjacent.
\[
\begin{array}{rrrrr}
(3,12)&(5,10)&(6,24)&(7,25)&(9,18)\\
(10,20)&(11,21)&(12,17)&(13,22)&(14,19)\\
(17,6)&(18,5)&(19,28)&(20,9)&(21,26)\\
(22,11)&(24,3)&(25,14)&(26,13)&(28,7)
\end{array}
\]
Consequently in either star two distinct vertices have only the
centre as common neighbour precisely for index differences in
$S=\{\pm1,\pm2,\pm4,\pm8,\pm16\}$ modulo 31. Indeed the table tests
this for the index zero, and the rotations of each star give arbitrary
differences.

A permutation preserving this last relation and fixing zero sends 1 to
some $s\in S$. Multiplication by $s^{-1}$ preserves the relation, so it
suffices to treat the stabilizer of 0 and 1. Start with colours 3 at zero,
1 at one and 0 elsewhere. Replace $c(i)$ simultaneously by
\[
 \left(17c(i)+\sum_{a\in S}c(i+a)^2\right)\bmod 4093.
\]
Any such stabilizer preserves every subsequent colouring. The numbers
of colours, starting at round zero, are $3,6,18,30,31$. Thus every
index is fixed. This only needs injectivity of the last colouring.

Of the 100 pairs of possible multipliers in the two stars, the table
allows just $(s,s)$ for $s=1,2,4,8,16$. For $c=0,\ldots,4$, right
multiplication of charts by $F^{-c}$ realizes $(2^c,2^c)$. Indeed
$R^jF^{-c}=F^{-c}R^{2^cj}$, $F$ commutes with $M$, and the left
factor $F^{-c}$ is absorbed by $H$. In particular, fixing the first
star pointwise fixes the other
star pointwise. By transitivity on ordered edges this argument propagates
along any walk. Hence there are exactly five possibilities in the ordered
edge stabilizer, and
\[
 129024\cdot31\cdot5=19998720
\]
automorphisms of the component. A symmetry preserving type at one
vertex can be matched on an incident ordered edge by a coordinate
permutation. The residual stabilizer acts by one of the five coordinate
turns just proved. Conversely every coordinate permutation preserves
type, which proves the criterion even if the target component differs
from the source.

### Independent computation

The optional file crosscheck.cpp enumerates normalized ordered bases in
$K$ and reduces the quadratic rows by polarization. It determines the
neighbours of each standard root by rank, transports them to all vertices,
checks reciprocity and performs breadth-first searches from both sides.
It also checks the squares and the finite colour argument. Its extra
joint counts by distance and dimension of intersection are computational
observations. Neither this program nor its output is an input to Lean.

Run `c++ -O2 -std=c++20 crosscheck.cpp -o crosscheck` and then
`./crosscheck`. Compare the line beginning `squares (right, left)` with
the table of $(i,j)$ above. The executable checks the size of the list
and the compatible multipliers. It assumes the two specified parent
types. Their completeness is proved in Lean.

## Reproduction

Run `bash reproduce.sh` in this directory with Git, elan, Bash, GNU
coreutils and Python 3. Fetching pinned dependencies needs network
access on the first run. The script checks SHA256, builds with
Lean 4.35.0 and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`, replays
207 solution modules using leanchecker, elaborates the challenge,
audits 23 roots and checks 23 deliberate type errors from
`Negative.txt`. The independent challenge is outside the solution import
graph. The solution uses only propext, Classical.choice and Quot.sound.

For a separate comparison use the
[pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
with `comparator.json`. The reproduction script itself does not run
Comparator. See `VALIDATION.json` for the local comparison record,
which distinguishes earlier identical builds from fresh compilation.
The comparison included con-ron, NanoDa and the Lean kernel.

## Sources and attribution

- [Optimal binary linear codes of length ≤ 30](https://doi.org/10.1016/S0012-365X(99)00135-1) — The publisher abstract reports the two binary [32,11,12] codes. We have used the abstract for attribution only.
- [Minimum lengths for codes with given minimal primal and dual distance](https://www.moi.math.bas.bg/oc2009/a4.pdf) — Page 23 gives the two parent classes, their enumerator and group orders, and two length-31 classes. We prove the parent classification without a classification table.
- [Optimal Subcodes of Self-Dual Codes and Their Optimum Distance Profiles](https://arxiv.org/abs/1203.1527v4) — Section 5.4 constructs an inequivalent pair with intersection of dimension ten. This already gives an edge between types.
- [Optimal Subcodes of Second Order Reed-Muller Codes and Maximal Linear Spaces of Bivectors of Maximal Rank](https://doi.org/10.1023/A:1008343829143) — Abstract consulted for the two orbits and their geometric interpretation. Here the common affine space is derived intrinsically from the coordinate group.
- [The classification of flats in PG(9,2) which are external to the Grassmannian G1,4,2](https://doi.org/10.1007/s10623-004-4855-6) — Abstract consulted. The two orbits of external projective four-flats and stabilizer orders give the corresponding orbit sizes. We also determine the connected components and certify distances.
- [Classification of partial spreads in PG(4, 2)](https://webspace.maths.qmul.ac.uk/l.h.soicher/partialspreads/PG42new.pdf) — See Section 2.3.1 and the discussion following Theorem 2.1 for the two orbits of external four-flats. The partial-spread graphs use a different adjacency rule.
- [The permutation group of affine-invariant extended cyclic codes](https://doi.org/10.1109/18.556607) — Apply Proposition 5 in the usual field labelling and use that dualizing the extended code preserves its permutation group. Here we recover the antipode from equality of coordinate groups.
- [Infinite families of 2-designs and 3-designs from linear codes](https://arxiv.org/abs/1607.04813v1) — The minimum-support designs are related to the parent library. We do not require a classification of designs.
- [Weight distributions of cosets of two-error-correcting binary BCH codes, extended or not](https://doi.org/10.1109/18.333859) — The exponent-three parent has a related coset description. We use the included formal classification of its hyperplanes.
- [Cyclic completely regular codes C₁,₅](https://doi.org/10.1007/s10623-026-01860-8) — Theorem 2.5 gives a related inequivalence argument. The two vertices with the same permutation group are inequivalent as codes.
- [The [32,10,12] TFCI code](https://aeb.win.tue.nl/codes/tfci/tfci.pdf) — Related length-32 subcodes. The present vertices have dimension eleven.
- [Bounds on the minimum distance of linear codes](https://www.codetables.de/) — Known bounds for lengths 13, 19 and 32. The proof includes its own shortening argument and attainment at length 19.

See `formalization.yaml` for the relationship to each earlier formalization.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed. The earlier assistance included an index-swap argument
from DeepSeek Flash in the shared library and earlier checks by MiMo.
Separate Codex sessions contributed the independent agent reviews.

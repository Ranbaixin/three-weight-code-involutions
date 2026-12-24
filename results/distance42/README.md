# Weight 28 in binary codes of length 42 and minimum distance at least 20

Let $A_j$ count the words of weight $j$ in a binary linear code of length 42.
The only restriction on nonzero words is a lower bound of 20 on their weight.
In particular the weight set, divisibility, full support, distinctness of
columns and symmetries are not hypotheses.

* **FlatGap.high_weight_four.** In any dimension, if there is a word
  of weight at least 32, then $A_{28}\le4$.
* **FlatGap.four_attained** and **FlatGap.four_attained_six.** In each of
  dimensions five and six this bound is attained with a word of weight 32.
* **FlatGap.rigidity.** In dimension six, $A_{28}\ge6$ forces full support
  and weight enumerator $1+49z^{20}+7z^{24}+7z^{28}$.
* **FlatGap.distance_spectrum.** In dimension six a nonnegative integer
  occurs as $A_{28}$ if and only if it is at most five or equal to seven.

The coordinates are linear forms on a finite vector space over the field
of two elements. The lower bound makes the encoding injective, so distinct
messages give distinct words. A message space of cardinality 64 has
dimension six. The spectrum and witnesses use concrete function spaces.

## The bound in the presence of a heavy word

Fix a word $u$ of weight $h\ge32$ and examine the $42-h$ positions
outside its support. A word $y$ of weight 28 has at least
$(28+20-h)/2$ ones there, by considering $y+u$. Thus it misses at
most $(36-h)/2$ positions. For distinct such words $y,z$, both $y+z$
and $y+z+u$ are nonzero. Indeed, if $y+z=u$, their common number of ones
there is $(56-h)/2$. This forces $h\le28$ because it is at most $42-h$.
Hence $y+z$ has at least $(40-h)/2$ ones there and at most $36-h$,
so $h=32$. The missing sets are disjoint pairs among ten positions.
The two weights in the coset of $y+z$ modulo $u$ then sum to 40 and
are both 20.

There are at most five disjoint pairs. If there were five, let $r_j$
be the number of the five words with a one at coordinate $j$.
We have $\sum r_j=140$ and $\sum r_j^2=500$ since two supports
intersect in 18 places. Outside $u$ every $r_j$ is four, so the sum
of the five words is supported on $u$. It is either zero or $u$,
since otherwise this sum and its translate by $u$ are nonzero and
their weights add to 32. In the first case all $r_j$ are even,
so $\sum(r_j^2+6r_j)$ must be divisible by eight, contradicting 1340.
In the second case $r_j$ is odd on $u$, so $500+7\cdot32$ must be
divisible by eight, again impossible. This is the argument in
`HighSupport.lean` and `FourBound.lean`.

## Equality in two dimensions

In dimension five, take each column $(1,v)$ with multiplicity
$\operatorname{wt}(v)$ for $v\in\mathbb F_2^4$, and each $(0,v)$
twice when $\operatorname{wt}(v)\ge3$. Counting the 32 messages gives
frequencies $1,24,2,4,1$ at weights $0,20,24,28,32$.

Here is one way to derive the extra row of the six-dimensional example.
Index old columns by $t=(d,v)$. Set
$$
Y=\{(ab+bc+ca,a+b+c,a,b,c):a,b,c\in\mathbb F_2\},\quad
z_t=-\tfrac14\sum_{y\in Y}(-1)^{t\cdot y}\quad(t\ne0).
$$
Among the $m_t$ copies of $t$, append a zero to $(m_t+z_t)/2$ and a one
to the rest. For $d=0$ the sum gives $z_t=0$ except at $v=1111$,
where it gives $-2$. For $d=1$ the quadratic part has polar radical
spanned by $111$. Translation by $111$ cancels the sum for even
$\operatorname{wt}(v)$. For odd weight the sum has magnitude four by
squaring and summing over differences. These values give integral,
nonnegative copy counts. Orthogonality gives
$\sum_{t\ne0}z_t(-1)^{x\cdot t}=2-8[x\in Y]$, so the new coset has 24
words of weight 20 and eight of weight 24. The message distributions are
an explanation of the construction. `FourSharp.lean` and `SixSharp.lean`
verify the witness conditions directly from all 42 columns by kernel
reduction. No external enumeration is required.

## Why six weight-28 words force a three-weight code

Suppose now there are 64 messages and $b=A_{28}\ge6$. Write $w(x)$
for the weight of message $x$, and put $\Delta(0)=0$ and
$\Delta(x)=w(x)-20$ for $x\ne0$. If $r$ columns are zero, summing
over the message space gives $84-32r$. On a slice $H_a=\{x:a(x)=1\}$
for a nonzero linear form $a$, the sum is $16(2-r+m_a)$, where $m_a$
counts copies of $a$. This follows by summing each column separately.

Subtract eight on each weight-28 message. If any weight is odd,
the odd messages form another slice. Subtract one on that slice too.
The remaining mass is nonnegative and equals $84-32r-8b-32$, hence
exactly four. Yet every slice sum is a multiple of eight, since two
slices meet in 16 or 32 messages. Every nonzero message belongs to
some slice and the mass at zero is zero. This is impossible.

All weights are now even. The function $q(x)=w(x)/2\bmod 2$ has
bilinear polar form $B$ given by the dot product of codewords.
Its support $O$ is disjoint from the weight-28 messages and needs
at least two excess units per point. Thus $|O|\le18$.
If $O$ is nonempty, differencing along $h\in O$ gives $1+B(x,h)$,
nonzero at least 32 times, so $|O|\ge16$.
For $W_a=\sum_x(-1)^{q(x)+a(x)}$, grouping by the difference gives
$$
W_a^2=64\sum_{h\in\operatorname{rad}B}(-1)^{q(h)+a(h)}.
$$
Thus $8\mid W_0$ and $28\le W_0\le32$, forcing $W_0=32$ and $|O|=16$.
On the radical $q$ is linear, so all nonzero $W_a$ have magnitude 32.
For $a\ne0$ we get $|O\cap H_a|=8+W_a/4$. Subtracting two more units
on $O$ after the weight-28 subtraction again leaves four units with
every slice sum divisible by eight. This contradiction shows $O$ is empty.

All weights are divisible by four, and the first bound rules out weights
at least 32. The remaining nonzero weights are 20, 24 and 28.
For clarity, let $A$ be the messages of weight 24. Then
$|A|+2b=21-8r$, so $|A|$ is odd and at most nine. On every double
slice $f=g=1$ the weight sum is divisible by eight, by counting the
contribution of each column under three linear constraints. Reducing
modulo eight shows that the number of points of $A$ on the slice is
even, including when $f=g$. Evaluation on $A$ is self-orthogonal.
Consequently each side of every linear cut of $A$ has vector sum zero.
Its zero side is odd and has at least three points, while a nonempty
one side is even and has at least four. Thus $|A|\ge7$.
If $|A|=9$, the nine distinct points span dimension four by
self-orthogonality. The complement among the fifteen nonzero points
of that span is also self-orthogonal. Its six points span dimension
three and omit one nonzero point, contradicting their zero sum.
Hence $|A|=7$, $r=0$, $b=7$, giving the enumerator above.

For attainability, `Sharp42.lean` uses the projections certified in
`PlaneSpectrum.lean`. Each collapses six positions to zero. After those
six positions are removed the remaining 42 columns give the required
code. The double-label count equals the number of weight-28 words by
the first and second moments. This provides examples for all seven
values. The unrestricted upper bound uses no hypothesis of liftability.

## Prior work and scope

The [earlier extension proof](https://github.com/Ranbaixin/three-weight-code-involutions/tree/bf874f1c308772527960d20506abfce3b35f74b4/results/flat-extensions)
supplies the restricted spectrum constructions and counting lemmas.
Kurz reports 35 classes of binary $[42,6,20]$ codes in
[Section 5, Table 2](https://arxiv.org/pdf/2401.00418#page=21).
That table gives locality counts. The present proofs of the frequency
gap and rigidity work without the catalogue. The more restricted
doubly even case and a useful divisibility criterion appear in
[Kurz, Table 1 and Proposition 2.4](https://arxiv.org/abs/1906.02621).
The criterion also gives a shortcut for the three-weight exclusion
of six and for the half-weight argument. We prove the necessary
slice and character-sum facts here. We make no claim of a first
classification or of an exhaustive literature search.

The six-dimensional example is equivalent to a transform of an entry in
the [existing data](https://zenodo.org/records/3957236). No new class is claimed.

## Reproduction

Run `bash reproduce.sh` here with Bash, Git, Python 3, GNU coreutils and
elan. The first run fetches pinned dependencies. The script checks
SHA256, builds both sides, replays all twenty solution modules and audits
the five roots. Only `DistanceChallenge.lean` has intentional placeholders.
The solution never imports the challenge. Local comparison used Lean,
con-ron and NanoDa. See `VALIDATION.json`, `comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

Five type tests replace four by three in the upper bound, demand five in each construction, change 49 to 50 and replace seven by six in the spectrum. The original proof terms all fail with the altered types.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.

# Upper bound

Restrict to a six-dimensional subspace of the common kernel. Translate the resulting labels by the restriction of $a$. Let $m_b$ count translated labels equal to $b$ and $W(x)=\sum_b m_b(-1)^{b(x)}$. Translation changes the unshifted sum only by a sign. Thus $W(0)=48$ and every other value is $0,\pm8$. Suppose at least seven positions have translated label zero.

Put $f=(8+40[0]-W)/8$. This function is zero at zero and takes values in $\{0,1,2\}$. Its unnormalized transform satisfies
\[
 F(b)=64[b=0]+5-8m_b,\qquad N=\sum f=69-8m_0\le13.
\]
All the transform values are 5 modulo 8, so $(F-5)(F+3)\ge0$. Inversion gives $\sum F=0$. Parseval gives
$15\cdot64\le\sum F^2=64\sum f^2\le128N$.
This leaves only $N=13$, including the cases with more than seven proposed zeros.

Form the list $L$ with $f(x)$ copies of $x$. Each nonzero $b$ hits $(13-F(b))/2=4+4m_b$ list entries with value one. Thus the evaluation code on $L$ has dimension six, length 13 and all weights divisible by four. The following argument excludes it without a classification theorem.

Set $\chi_b(x)=(-1)^{b(x)}$. For every $b$ the product $\prod_{x\in L}(1+i\chi_b(x))$ equals $(1+i)^{13}=-64-64i$, since each negative sign multiplies the product by $-i$. Sum its real plus imaginary part over $b$ to obtain $-8192$. Expand by subsets of list indices. Each subset contributes its character sum, either 0 or 64, with coefficient $+1$ or $-1$. The unsigned total is $\sum_b\prod_{x\in L}(1+\chi_b(x))=2^{13}$ since every nonzero form hits the list. The empty subset contributes $+64$, making the signed sum at least $-8192+128$, a contradiction. In Lean the pair recurrence tracks real plus imaginary part and real minus imaginary part over the integers. The lower bound on the first component retains the empty term throughout induction.

For sharpness the first six columns of the witness in Extremal.lean are three pairs. The three values span an affine space of dimension at most two. See PlaneSolution.lean for the anchor check.

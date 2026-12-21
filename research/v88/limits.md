# V88 · What can improve the linear construction?

LISTS-088. Hand proof for review. Optional companion to [linear.md, §3](linear.md). These are limits on certain ways of bounding the price. None gives a new lower bound on the price itself. Work over a field. Write $T_i=u_{i_1}\otimes\cdots\otimes u_{i_n}$, $i\in\{0,1,2\}^n$, with $u_0=(1,0),u_1=(0,1),u_2=(1,1)$. Write $L=\log 3,\ k=\log2$ and let $H$ be binary entropy in natural units. The clipped corner has chord length $c=\|A-B\|$ and width increment $d=V(\{A,B,z\})-c>0$.

The [finite checks](../../diagnostics/limits88.py) test all 328 spanning product dictionaries in two coordinates over $\mathbb F_2$, coefficient supports and independence of the squares up to four coordinates, and 4,356 ordered pairs of nonzero subspaces of binary polynomials of degree below four. The polynomials are multiplied without truncating.

## 1 · Lists of product words

Suppose every $T_i$ is a linear combination of at most $q$ entries of a common list of $m$ product words $T_j$. Coefficients are arbitrary. For every integer $1\le r\le n+1$ we have

$$
3^n(1-q2^{-r})\le m\sum_{b=0}^{r-1}\binom nb.
$$

Fix $i$. At each position independently choose one of the two wrong colors uniformly, and a linear form vanishing on that color but nonzero on $u_{i_\ell}$. The trine lines are pairwise distinct over every field. The product form survives on $T_i$, so it must survive on some term in the chosen expansion. On a given $T_j$ its survival probability is $2^{-b}$ at Hamming distance $b$. Terms at distance at least $r$ contribute at most $q2^{-r}$ by a union bound. Sum the remaining survival probabilities over the whole list and then over $i$. Each list entry has $\binom nb2^b$ targets at distance $b$, giving the inequality.

Consequently if $q\le 2^{pn+o(n)}$ with $0\le p<1/2$, the list rate obeys

$$
\liminf_n\frac{\log m}{n}\ \ge\ L-H(p).
$$

Take $r=\lceil (p+\epsilon)n\rceil$ with $p+\epsilon<1/2$, then send $\epsilon$ to zero. The construction in [linear.md](linear.md) costs $L-H(p)+pk$ for $p<1/3$. Thus for the right-angle corner, even optimizing this type of list could improve the quoted gain by a factor of less than two. The saving relative to $dL$ in the bill $(d\log m+c\log q)/n$ is at most

$$
\max_p\{d H(p)-cpk\}=d\log(1+2^{-c/d})
  < 2d\log(1+2^{-1-c/d}).
$$

For a precise limiting interpretation, pass to a subsequence realizing the best limiting saving on which the two rates converge. If the expansion rate is at least $k/2$, its charge alone exceeds $d L$ at this corner. Otherwise apply the rate inequality above.

## 2 · Lists without short linear dependencies

Allow arbitrary list vectors, including infinitely many choices. If every subset of at most $3q$ distinct vectors is linearly independent and each $T_i$ is a combination of at most $q$ list vectors then

$$
q\ \ge\ (4/3)^n .
$$

Indeed choose one expansion per word. Holding all positions except one fixed gives a three-term identity $T_{\dots 0\dots}+T_{\dots 1\dots}=T_{\dots 2\dots}$. The three expansions involve at most $3q$ atoms between them. By independence the coefficient of **each** list vector satisfies the same identity. Any nonzero function satisfying these identities has support at least $2^n$. At least two of the three slices on the last coordinate are nonzero, and the argument repeats on each. At least $2^n$ distinct list vectors occur by the dimension of the span of the targets. Counting all nonzero coefficients therefore gives $3^n q\ge 4^n$.

This applies, for instance, to vectors $(1,t,\ldots,t^{D-1})$ in dimension $D\ge2^n$, under any common injective change of coordinates, when $3q\le D$. Any $D$ distinct vectors of this form are independent by the Vandermonde formula. If $3q>D$, the displayed lower bound follows already for $n\ge3$. A noninjective projection can introduce short dependencies.

## 3 · Interpolating a single value and retaining a diagonal

Here is a separate limitation on a possible generalization of [ERH Lemma 6.1][tap]. Suppose one uses a family of functions $f_1,\ldots,f_{2^n}$ in a commutative integral domain over the field, whose joint values at suitable evaluation points include nonzero multiples of all $T_i$. Evaluation here means an algebra homomorphism to a field extension. Let $\mathcal A$ be their linear span and $\mathcal B$ any nonzero finite-dimensional space of functions in the same domain. Use the notation $\mathcal A\mathcal B$ for the linear span of all products. Then

$$
 M=\dim\mathcal A\mathcal B,\qquad D=\dim\mathcal B
 \quad\Longrightarrow\quad M^2/D\ \ge\ 3^n .
$$

Indeed the $3^n$ vectors $T_i\otimes T_i$ are independent. In one position the two squares of the coordinate vectors and the square of their sum are independent, including in characteristic two. Tensor the one-position assertion and regroup factors. Evaluating the products $f_j f_\ell$ now gives $\dim\mathcal A^2\ge 3^n$. One can take a common extension containing all evaluation points, or note that here each evaluation row is projectively defined over the base field.

For the other inequality use a linear version of the minimal growth argument of [Petridis][petridis]. Choose a nonzero subspace $\mathcal X\subseteq\mathcal B$ minimizing $\rho=\dim(\mathcal A\mathcal X)/\dim\mathcal X$. This is possible since only finitely many dimension pairs occur. For a basis $y_1,\dots,y_s$ of $\mathcal A$, let
$$
 E_j=\sum_{i\le j} y_i\mathcal X,\qquad
 \mathcal X_j=\{x\in\mathcal X:y_jx\in E_{j-1}\},\qquad E_0=0.
$$
The growth of $E_j$ is $\dim\mathcal X-\dim\mathcal X_j$. Since $y_j\mathcal A\mathcal X_j\subseteq\mathcal A E_{j-1}$, the growth of $\mathcal A E_j$ is at most
$$
 \dim(\mathcal A\mathcal X)-\dim(\mathcal A\mathcal X_j)
 \le \rho(\dim\mathcal X-\dim\mathcal X_j).
$$
Multiplication by $y_j$ is injective here. Summing and using multiplication by a fixed nonzero member of $\mathcal X$ gives
$$
\dim\mathcal A^2\le\dim(\mathcal A^2\mathcal X)
   \le \rho\,\dim(\mathcal A\mathcal X)
   = \rho^2\dim\mathcal X \le M^2/D .
$$

Thus any bill paying for a shared label of size at least $M$ on $\{A,B,z\}$ and crediting a retained label of size $D$ on $\{A,B\}$ is at least
$$
(c+d)\log M-c\log D
=d\log(M^2/D)+(c-d)\log(M/D)\ \ge\ dnL
$$
when $c\ge d$, since $M\ge D$. This includes the right-angle corner. The assumption here is that one pays for interpolation on the **full product space** $\mathcal A\mathcal B$. The argument imposes no such charge on a general degeneration or on a construction combining several different evaluations. For univariate polynomial coordinates of degree at most $m$, the simpler bound $2m+1\ge 3^n$ follows from $\dim\mathcal A^2$ alone.

[tap]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=38
[petridis]: https://arxiv.org/abs/1101.3507

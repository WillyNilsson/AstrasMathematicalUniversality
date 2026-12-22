# V88 · Proof of the fixed-size equivalence

[Test](fourtest.md) · [Lean index and checks](fourchecks.md)

Write $R(n)=\log\operatorname{rad}(n)$ for $n>0$. Put
$$
 A=ab(a+b),\quad B=(a+2b)(2a+b)(b-a),\quad D=a^2+ab+b^2,
 \quad X=\log(a+b).
$$
All three integers are positive for $0<a<b$. Throughout $\tau=\log(4/3)/\log 4$, $\kappa=1+3\tau$, and $q_*=\kappa^{-1}$.

## 1 · What the ranks count

The three matrices have the common pattern
$$
 \begin{pmatrix}
 0&0&0&M\\
 0&x&y&0\\
 0&y&x&0\\
 M&0&0&0
 \end{pmatrix},\qquad
 (M,x,y)=(a,b,-c),\ (b,a,-c),\ (c,-a,-b).
$$
Thus $M+x+y=0$, $S=x-y>0$ and $x,y$ are coprime. The two outer pivots are $M$. On the middle two rows use Bézout coefficients $ux+vy=1$. The row matrix with rows $(u,v)$ and $(y,-x)$ has determinant $-1$. It produces an upper triangular block with diagonal $1,y^2-x^2=MS$. Subtract a multiple of the first column to remove the off-diagonal entry. Hence the Smith form is $\operatorname{diag}(1,M,M,MS)$ with determinant $M^3 S$. [SignedFour](lean/V88/SignedFour.lean) checks explicit four-dimensional left and right operations. They remain invertible at 2.

Thus $R_{J,p}$ is one at $p\mid M$, three at $p\mid S$ with $p\nmid M$, and four otherwise. The common divisor of $M,S$ divides 2. Use subadditivity of the log radical for the lower bound on the secondary contributions, and $a+2b,2a+b\le2c$, $b-a\le c$ for the upper bound. Since $a,b,c$ are pairwise coprime, [the actual sums satisfy](lean/V88/SixLoss.lean)
$$
 R(A)+\tau R(B)-3\tau\log 2\ \le r
 \ \le R(A)+\tau(3X+2\log 2).
 \tag{1}
$$
This avoids any assumption that the three secondary factors are coprime. In fact their pairwise gcds divide 3. Only the displayed inequalities are needed. Also
$$
 h=(3X+\log(b-a))/4\le X,\qquad
 X\le h+\log 2\quad\text{if }c\le2(b-a).
 \tag{2}
$$

## 2 · Two applications of abc give the forward direction

In logarithmic form rational abc is $R(A)\ge(1-\varepsilon)X-O_\varepsilon(1)$ for every $\varepsilon>0$. Apply it again to the normalized equation
$$
 \boxed{27 A^2+B^2=4D^3.}
 \tag{3}
$$
Indeed $D$ is coprime to $a,b,c$ by reduction or by $D+ab=c^2$. The gcd $g$ of $27A^2$ and $4D^3$ divides 108. The primitive sum on the right is at least $c^6/216$ since $c^2\le2D$. The log radical of all three normalized terms together is at most
$$
 R(A)+R(B)+2X+\log108
$$
by $D\le c^2$. Taking $0<\varepsilon\le1$ gives $R(A)+R(B)\ge(4-6\varepsilon)X-O_\varepsilon(1)$. Equation (3) is the degree-six discriminant identity, also obtained from the classical Legendre parameter for the $j$-invariant. Its polynomial verification and the gcd bound are [included here](lean/V88/SixDivisor.lean).

Give the first estimate weight $1-\tau$ and the second $\tau$. By (1),
$$
 r \ge \big(\kappa-(1+5\tau)\varepsilon\big) X-O_\varepsilon(1).
$$
Thus for every $s<\kappa$ positive, $s h\le r+O_s(1)$. This is precisely the desired bound at $q=1/s$. The same proof allows the maximum of the three determinant heights since each is at most $X+\log 2$.

## 3 · Why the third determinant suffices in reverse

Suppose $(\kappa-\delta)h\le r+C$ with $0\le\delta\le1$. On triples satisfying $c\le 2(b-a)$, (1) and (2) give
$$
 (1-\delta) X \le R(A)+C'
 \tag{4}
$$
uniformly. The logarithm of $b-a$ could be too small to use (2) on every triple. To deal with the rest use a different primitive sum. When $2(b-a)\le c$ put
$$
 x=(b-a)^2,\quad y=4ab,\qquad x+y=c^2.
$$
Now $3x\le y$ and $\gcd(x,y)\mid4$. Dividing through by the gcd gives $r'+s'=c'$ with $0<r'<s'$ and $c'\le2(s'-r')$. Moreover
$$
 2X\le\log c'+\log4,\qquad
 R(r's'c')\le R(A)+X+\log4 .
$$
Apply (4) to the new triple. It follows that $(1-2\delta)X\le R(A)+C'+2\log4$. The same conclusion holds on the first region. Exchange $a,b$ if necessary and include the sole equal primitive pair $(1,1)$ at bounded cost. Taking arbitrarily small positive $\delta$ proves full abc. The second application of (4) and all boundary cases are [checked in Lean](lean/V88/SixWide.lean).

## 4 · Failure at and below the endpoint

At $\delta=0$, the same argument would give $X\le R(A)+O(1)$. Take $a=1$, $c=3^{2^n}$, $b=c-1$. By repeated squaring $b=2^{n+1}t$ with $t$ a positive integer. Thus $R(A)\le\log 6+\log t$ and $X-R(A)\ge n\log2-\log3$. This is unbounded, ruling out $q=q_*$ and smaller positive coefficients. [SixEndpoint](lean/V88/SixEndpoint.lean) proves this directly.

These elementary obstructions at the conventional exponent one are standard. See also the introduction to [OpenAI, *The abc conjecture*][paper]. The manuscript's Theorem B applied to the squarefree product of the six linear factors is another route to the six-point lower bound in §2. We use (3) so the only arithmetic estimate assumed in that direction is ordinary rational abc.

[paper]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf

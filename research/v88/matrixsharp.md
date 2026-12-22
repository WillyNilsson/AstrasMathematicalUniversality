# V88 · Sharp loss from a two-sided reading bound

[Rank test](matrixread.md) · [Volume proof](matrixvolume.md) · [Formal scope](matrixreadchecks.md)

## 1 · An asymptotic coefficient independent of matrix dimensions

Along a sequence with $A\to\infty$ suppose $H\le e^A$, $B\ge1$ has $\log B=o(A)$ and (28) holds for every integral row of norm at most $e^{\eta A}$, for fixed $\eta>0$. Here impose the same bound $B$ on both row and column sums of absolute coefficients of $L$. Put $r=\operatorname{rank}L(D)>0$, $k=\operatorname{rank}L(U)$. Then
$$
 \liminf \frac{k}{r}\ \ge\ \frac{2\eta}{1+2\eta}. \tag{34}
$$
Indeed use $b=\lfloor e^{\eta A}/B\rfloor$. Restrict to a nonsingular $r$ by $r$ minor on $D$ and let $k'\le k$ be its rank on $U$. Then (31) yields
$$
 2(r-k')\log(b+1)\le r\log2+k'(\log B+A).
$$
Divide through by $r A$, use $\log(b+1)/A\to\eta$ and rearrange. This proof allows $r$ to grow arbitrarily fast. If $\log B\le\beta A$ for $0\le\beta<\eta$, the same argument gives the lower bound $2(\eta-\beta)/(1+2\eta-\beta)$. A bound on just one side suffices for (30), which has a different coefficient.

For the negative alternative of [quadgrid](quadgrid.md), the entry bound there implies the required sum-norm hypothesis. At $A=(\log P)^2$ all polynomial coefficient budgets are allowed by (34). For example group the two incoming sites against the two outgoing sites. The crossing matrix is a permutation matrix of size $P^2$. The new matrix must have rank at least $(2\eta/(1+2\eta)-o(1))P^2$. In contrast, the cut grouping matching ends together has target rank one. The test only compares with the actual rank on that cut.

## 2 · Equality in the leading coefficient

Fix $d\ge2$ and let $P$ grow through multiples of $d$. Split the first wire's alphabet as $[d]\times[P/d]$, leaving the second wire alone. Replace the first $d$-symbol factor of the crossing by the integer matrix
$$
 W_{ij}=a^{d-1+i-j},\qquad 0\le i,j<d
$$
for integer $a\ge2$. Call the result $U$. This matrix is an outer product. The price on the square is exactly $4\log P-2\log d$ by the wire rules and the value zero for a pure tensor. The incoming-outgoing flattening has rank $P^2/d$ on $U$, and full rank $P^2$ on $D$. Both coefficient budgets equal $P^2$.

If $\|h\|_1<a$ then $h\cdot U=0$ forces $h\cdot D=0$. Group the terms on the support of the unchanged wires by the exponent of $a$. The absolute value of each signed coefficient is strictly below $a$. Successive reduction and division shows all vanish. The middle coefficient is exactly $h\cdot D$.

For a concrete schedule take $A=(\log P)^2$ and $a=\lfloor \exp(A/(2d-2))\rfloor+1$. Then $\log\max|U_x|=A+o(1)$. Equivalently take $A'=(2d-2)\log a$, so that $H=e^{A'}$ is exact and the allowed integral readings have budget $a-1$. Their logarithmic ratio tends to $\eta=1/(2d-2)$. The proof of (34) works with this convergent ratio in place of the fixed one, and its right side is precisely $1/d$. If using the Euclidean norm for the input height, add at most $2\log P=o(A)$ to the logarithm. This proves sharpness of (34) at these parameters. In particular a universally larger asymptotic constant multiplying $\eta$ as $\eta\downarrow0$ cannot be obtained from the short-row hypothesis alone.

The price loss here is constant at each fixed $d$. It does **not** give the fractional loss in (22). If $d$ is made a fixed power of $P$ to secure such a loss, this example loses the fixed positive $\eta$ because the exponents now grow with $d$.

## 3 · Why the primitive normalization is useful

Multiplying $U$ by a common integer does not change the row implications. It raises every nonzero $k'$-minor by the corresponding power and leaves the quotient in (31) unchanged. For example $M=m\begin{pmatrix}1&2\\3&6\end{pmatrix}$ has rank one, with both actions injective on $\{0,1\}^2$. The sum of absolute maximal minors is $12|m|$ and their gcd is $|m|$ for $m\ne0$. All primes in this common multiplier disappear exactly. Dividing by the gcd twice would eventually violate the lower bound 4.

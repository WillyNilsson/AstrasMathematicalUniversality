# V88 · Proof of the one-number reading

[Statement](padding.md) · [Limits of the conclusion](paddingfield.md) · [Verification](paddingchecks.md)

## 1 · The loss is a polynomial sample

Put $j_v=\operatorname{ord}_v(\mathfrak J)$ and $b_p=p^8$. At each finite place define
$$
 x_v=\sum_{j=1}^3 5^{j-1}\sum_{l=1}^4 b_p^{-E k_{v,j,l}/e_v}
       +125\, b_p^{-E j_v/e_v},\qquad a_v=R-x_v.
$$
This is ordinary addition of the power sums under direct sum. All exponents are integers. Each $x_v$ lies in $(0,R]$ and $a_v=0$ exactly when the place is inactive. The padded rank is $Q$ and the local power sum is $Q-R+x_v$. Thus the normalized reading is
$$
 Z=P(1/Q),\qquad P(u)=\prod_{v:\,a_v>0}(1-a_v u)^{m_v}.
 \tag{19}
$$
The integer multiplicities $m_v$ arise on multiplying by $d$ in the exponent. This step is essential for the rational-coefficient argument. [Lean checks this identity](lean/V88/PricePolynomial.lean) for the finite log sum.

Each active place contributes at least one factor two to the ideal norm bounded by $B$. Each $m_v\le d$, so $\deg P\le N$. The absolute sum of the coefficients is at most $(1+R)^N=A$. Locally $a_v$ has denominator dividing
$$
 p^{(\sigma/e_v)D_v},\qquad D_v=j_v+\sum_{j,l}k_{v,j,l}.
$$
After raising to $m_v=e_v f_v$ a common denominator for all coefficients of that factor is $p^{\sigma f_v D_v}$. The product of these bounds equals $N(\mathfrak J\prod_j\mathfrak a_j)^\sigma\le L$. There is **no factor of 125** in $D_v$. A common denominator for a sum need only clear each term. The order of the ideal of maximal nonzero minors is the sum of Smith orders by local diagonalization.

## 2 · Identifying the coefficients with error

Distinct rational numbers with denominators at most $L$ differ by at least $1/L^2$. Given the observed approximate value, recover the constant term as the nearest rational of denominator at most $L$, subtract it, multiply by $Q$, and repeat through degree $N$. After $j$ steps the error due to the original sample has absolute value less than $Q^j/(4L^2 Q^{N+1})$. The contribution from later coefficients is at most $A/(Q-1)\le 2A/Q\le1/(4L^2)$. The total error is strictly less than half the grid separation. This proves unique recovery by induction. [The independent Lean argument](lean/V88/PriceDecode.lean) compares two putative records directly.

The factors of $P$ recover the multiset of positive $a_v$ with repetitions $m_v$. Equivalently use the monic polynomial $T^{\deg P}P(1/T)$ whose roots are the $a_v$. A zero $a_v$ would contribute the constant factor one. It is intentionally excluded. The constant polynomial corresponds to the empty list.

## 3 · Returning to arithmetic orders

For each recovered $a_v$, set $x=R-a_v$. Its reduced denominator is a positive power of exactly one prime $p$. Indeed $x$ is a finite base-$p^8$ fraction. Each digit is at most $249<256$, and at least one digit occurs strictly after the radix point. Thus $x$ cannot be an integer. Use the terminating expansion.

Digit $h$ at position $b_p^{-h}$, including $h=0$, has the form
$$
 n_1+5n_2+25n_3+125t,\quad
 n_j=\#\{l:E k_{v,j,l}/e_v=h\},\quad
 t=\mathbf 1_{\{E j_v/e_v=h\}} .
$$
Each $n_j$ lies in $\{0,1,2,3,4\}$ and $t$ in $\{0,1\}$. Division with remainder uniquely separates them. Thus cross-matrix correspondence at a place is retained. The marker position identifies $e_v$. At a rational prime where all indices coincide the field itself gives the answer. Where indices can differ the canonical marker has position zero for unramified places and $E/e_v$ otherwise. For an optional individually labelled group use the known positions instead. This gives the integer orders by multiplication by $e_v/E$.

The original truncated weight is $f_v\log p/d$, whereas the recovered multiplicity is $m_v$. Each repeated copy in the recovered multiset therefore has weight $\log p/(d e_v)$. This suffices for both the rank losses and determinant orders. In the marked array the minimum entry order is the common coordinate order because $a,b$ appear and span the coordinates integrally. It equals the first Smith order. Normalizing locally subtracts it from each of the four orders, as claimed.

## 4 · Size and scope

For a fixed field one may take $Q$ dyadic just above the bound. Then $\log Q=O_K(1+\log B)$ and the number of bits of absolute precision sufficient for $Z$ is $O_K((1+\log B)^2)$. The padding rank itself can be exponential in the input bit length. Converting a numerical margin to $Z$ also requires control of the infinite-place contribution, if present. No claim concerns computing a full comparison witness, the cost of representing every padded entry, or complexity of the upstream proofs.

For other fixed lists of ranks $r_1,\ldots,r_s$ the same hand proof uses multiplicities $\prod_{i<j}(1+r_i)$ for the $j$th matrix and $\prod_i(1+r_i)$ for the marker, and a base $p^u$ exceeding the new total rank. The separation is fixed after choosing the ranks and field.

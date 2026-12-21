# V88 · A strict obstruction at every prime

[Degree theorem](chargedcarry.md) · [The two matrix prices](chargedminors.md) · [Tests and handoff](chargedchecks.md)

**Hand theorem.** For every prime $p$ and depth $s\ge1$ put $P=p^s$. There is an actual list of linear reports at one receiver for which at an intermediate index $k$,
$$
 \boxed{b_k^0-b_k\ \ge\ c\big(2P-2-s(p-1)\big)>0.}
 \tag{1}
$$
This distinguishes the actual price from the equal-characteristic calculation of [the preceding note](chargedminors.md) at **every positive distance**. The full determinant orders agree. The gap in (1) is in a sum of orders. It does not assert a similar gap in the logarithmic price, which averages over a growing alphabet.

## 1 · Make the desired rows cheapest

Use the $2r$ digits, set $S$, ordinary quadratic $Q$ and function $f$ of [the carry theorem](chargedcarry.md) as coordinates of the **frequency vectors**. Thus $X^*=\mathbb F_p^{2r}$ and $0\in S$. Give every nonzero vector in $S$ a report of cost $c+M$ with an integer $M>2rc(p-1)$. The coordinate vectors belong to $S$, so the forms span. The low part is zero. Then $D(0)=0$, $D(\xi)=M$ on $S\setminus\{0\}$, and $D(\xi)\ge2M$ outside $S$.

Take $k=|S|$. For any $k$-set of rows $S'$ write $d(S')$ for the least total degree sum of a polynomial basis of functions on $S'$ over $\mathbb F_p$. This equals the minimum weight of a basis chosen from the columns $C_{\xi,\alpha}$ with weights $|\alpha|$. Indeed exponents can be reduced to the digit range without increasing degree, using $x^p=x$. Within that range the binomial polynomials have a degree-preserving triangular change of basis to ordinary monomials, with unit leading coefficients. Greedily extending the basis through the degree filtration minimizes the total.

If $S'$ differs by $a$ inserted rows, restrict its basis to the intersection. Retain $k-a$ independent columns there and extend to a basis on $S$ by $a$ columns of degree at most $2r(p-1)$ each. Consequently $d(S)\le d(S')+2ra(p-1)$. The weight penalty for $S'$ in (2) of [the minor formula](chargedminors.md) is at least $aM$. Thus the minimum in the equal-characteristic case uses $S$, and
$$
 b_k^0=(k-1)M+c\,d(S).
$$

## 2 · Substitute a column which vanishes after reduction

Choose a degree-adapted basis on $S$ containing $f$ at degree $2P$. This is possible by the degree theorem. At every level all other columns can be chosen from the binomial basis. At level $2P$ extend first by $f$ and then fill the remaining dimensions. The sum of the degrees is $d(S)$.

Lift the new column to the integer function $Q/P$ on $S$. The determinant of the selected matrix is a unit at $p$ since the reductions are a basis. Replace that column by $Q$, increasing the determinant order by exactly $s$. But $Q$ is an **integer sum** of degree-two binomial columns, each a product of two first powers. By linearity at least one of the resulting determinants is nonzero and has order at most $s$. Using it in the mixed-characteristic formula gives
$$
 b_k\le(k-1)M+c(d(S)-2P+2)+c(p-1)s.
$$
This proves (1), with strictness from $p^s\ge1+s(p-1)$. The denominator $P$ is only used on $S$, where divisibility is exact. No operation divides a general local row without paying for it.

## 3 · A 64 by 64 calculation

Take $p=P=2$, $c=1$ and **$M=2$**. Here a smaller weight than in §1 works. Use the 35 nonzero vectors of $S$ as the reports, all with multiplier $8$. The comparison involves the 64 characters. A vector outside $S$ is a sum of two elements of $S$, by grouping its first and second digits in each pair separately. Hence the row weights are $0,2,4$.

The ranks on the 36 rows of $S$ at degrees zero through four are $1,7,21,35,36$. For a direct check, write $z_i=x_i y_i$. The monomials containing no complete pair are independent by testing words with no complete pair. There are $1,6,12,8$ of these at degrees zero through three. Among the three $z_i$ the only relation is their sum, by testing exactly two complete pairs. At degree three also include one monomial $z_i u_j$ for each of the six digits $u_j$ from a different pair $j$, using a fixed $i\ne j$ for each $j$. For independence vary that one digit on inputs with the other two pairs complete. The other choice of $i$ gives no further dimension because $Q u_j=0$ on $S$ modulo two. The carry supplies the last dimension at degree four.

The minimum unrestricted degree sum on 36 distinct binary monomials is $6+30+42=78$. For $S$ the minimum with odd determinant is $6+28+42+4=80$. A row substitution costs at least two more, so no alternate row set improves the latter objective. On $S$ the degree-78 choices all have even determinant. Section 2 saves at least one unit, hence the mixed minimum is exactly $79$ before the row costs.

| Quantity | Over the 2-adic integers | Over power series in characteristic two |
|---|---:|---:|
| Sum of first 36 orders | 149 | 150 |
| Sum of all 64 orders | 374 | 374 |
| $\exp(P_d/d)$ at $d=\lambda=1$ | $3293/1024$ | $3285/1024$ |

The last row comes from [independent exact pivot calculations](../../diagnostics/charged88.py). In increasing order two middle entries $6,6$ in the second calculation become $5,7$ in the first. The conclusion concerns finite nontrivial valuations. At the trivial valuation both matrices have full rank.

# V88 · From one ordered pair of losses to the arithmetic estimate

[The fixed-size test](allcovers.md) · [Common normalization](padding.md) · [Why numerical recovery alone left a gap](paddingfield.md)

**Hand theorem for review.** There is an order-only test at one fixed positive rate and one fixed distance, with two matrices of the **same rank**. For every fixed number field the family of these inequalities for all coefficients above the sharp threshold is equivalent to fixed-field abc. It does not require the numerical decoding or the ramification marker of the preceding note. It does require comparing two losses. No implication from nonnegativity of each product margin separately is asserted.

## 1 · A uniform way to count each prime once

Keep the common rate $\lambda>0$ and use distance $g=\lambda/2$. Write $\mathcal L$ for the aggregate finite loss in (18), in log-price units. Let $X$ be integral with $R\ge2$ columns, rank $R$, and entries generating the unit ideal. For integer $n\ge1$ stack the matrix over $n!$ times the identity, writing
$$
 Y_n(X)=\begin{pmatrix}X\\ n! I_R\end{pmatrix},\qquad
 W=\mathcal L(X),\qquad U_n=\mathcal L(Y_n(X)).
$$
The $U_n$ increase from $U_1=0$ to $W$, becoming exactly constant. If $B\ge2$ is an integer upper bound for the norm of the ideal of $R$-rowed minors, $U_B=W$. Indeed for every positive Smith order $k$ at a place over $p$, $p^k\le B$ and the exponent of $p$ in $B!$ is at least $k$.

Put $\ell_n=\log((n+1)/n)$ and define
$$
 S(X)=\frac{1}{g\log R}\sum_{n=1}^{B-1}\ell_n(W-U_n)
     =\frac{1}{g\log R}\sum_{n=2}^{B}\log n\,(U_n-U_{n-1}).
$$
The second equality is summation by parts. With $r_v$ the rank after reduction at $v$,
$$
 \boxed{ S(X)=\sum_{v\ {\rm finite}}\frac{f_v\log p}{d}
        \frac{\log(R/r_v)}{\log R}+O_{K,R}(1). }
 \tag{21}
$$
The constant is uniform in **all** the entries and the determinant size. The filters $n!I_R$ only use integers. They require no list of bad primes.

**Proof.** Fix a place above $p$ with ramification index $e$ and Smith orders $k_i$. Stacking clips every order at $e\,\operatorname{ord}_p(n!)$. This follows by diagonalizing the upper block and undoing the column operations on the bottom rows. In the local power sum put
$$
 A=\sum_i p^{-2k_i/e},\qquad
 A_n=\sum_i p^{-2\min(k_i/e,\operatorname{ord}_p(n!))}.
$$
The local contribution to $(W-U_n)/g$ before the factor $n_v$ is $\log(A_n/A)$. We have $A\ge r_v\ge1$. For $n<p$ this log equals $\log(R/A)$ and the sum of the weights through $p-1$ is $\log p$. The missing amount relative to $\log p\log(R/r_v)$ is at most $R(\log p)p^{-2/e}$ by $\log(1+t)\le t$. One can sum to infinity since every term beyond $B$ vanishes.

For $hp\le n<(h+1)p$ with $h\ge1$, the factorial contains at least $h$ factors of $p$. Hence $0\le\log(A_n/A)\le R p^{-2h}$. This block has total weight $\log((h+1)/h)\le\log2$. The full tail is at most $R\log2/(p^2-1)$. For unramified primes, the head and tail errors therefore sum to a constant even when summed over **all** rational integers $p\ge2$ in place of primes, since the local weights over a rational prime sum to one. At the finitely many ramified primes, replacing $n_v=e f_v/d$ by $f_v/d$ in the leading term and paying the larger head errors also costs only a field-dependent constant. This proves (21).

## 2 · Compile one pair of matrices

Use the three rank-four matrices of [the marked test](allcovers.md). Integral projective coordinates over $K$ need not be primitive globally. If they generate an ideal $\mathfrak c$, stack copies of each matrix multiplied by generators of the fractional ideal $\mathfrak c^{-1}$. These copies are integral, and locally one copies a primitive matrix with the other copies removable by row operations. Call the resulting primitive matrices $X_1,X_2,X_3$. Use a common integer bound $B$ as above. Write $D$ for a column whose entries generate the ideal of maximal minors of $X_3$. Then $\mathcal L(D)=4\lambda h_3$ by the scalar rule.

Given $q>0$ put
$$
 m=\lceil\log B\rceil,\quad \gamma=\frac{4\lambda q}{g\log4},\quad
 t_n=\lfloor m\gamma\log n\rfloor,\quad c_n=t_{n+1}-t_n .
$$
For any positive integer constant $C$ define
$$
 \begin{aligned}
 L&=D^{\otimes m}\otimes
     \bigotimes_{j=1}^3\bigotimes_{1\le n<B}Y_n(X_j)^{\otimes c_n},\\
 R_C&=C^m\cdot\bigotimes_{j=1}^3 X_j^{\otimes t_B}.
 \end{aligned}
$$
Both ranks are $4^{3t_B}$. Empty tensor products are units. In particular at the fixed separation the global geometric prices coincide. All exponents are nonnegative. For rational $q$ the floors can be decided by comparing integer powers after clearing the denominator in $8mq\log_4 n$.

The test is the single order comparison
$$
 \mathcal L(L)\le\mathcal L(R_C).
 \tag{22}
$$
No individual prime is assigned its own rate. Loss is additive on tensor products. By the product formula for the rational integer $C$, its scalar contribution on the right is $m\lambda\log C$. For each cut write $Z_n=W-U_n$. This is decreasing and $Z_B=0$. Hence
$$
 \sum_{n<B} c_n Z_n=\sum_{n=2}^B t_n (Z_{n-1}-Z_n).
$$
Replacing $t_n$ by $m\gamma\log n$ increases the sum by at most $W$. Locally the loss is at most $g\log4$ and at most $\log_2 B$ rational primes can be active. Thus $W/m=O(g)$, uniformly. Equation (21) now gives
$$
 \boxed{\quad
 \frac{\mathcal L(L)-\mathcal L(R_C)}{4\lambda m}
     =h_3-q\,r-\tfrac14\log C+O_{K,q}(1).
 \quad}
 \tag{23}
$$
The error is independent of the triple and $C$.

## 3 · Exact implication and limit

For fixed $K,q$, (22) for all marked inputs with one suitable integer $C$ is equivalent to boundedness above of $h_3-q r$, by (23) in both directions. Consequently the collection for all rational $q>1/(1+3\tau)$ is equivalent to fixed-field abc, using density, nonnegativity of $r$ and [the sharp comparison](allcovers.md). For each $0<q\le1/(1+3\tau)$ the comparison fails for every constant $C$.

This construction spends $O_q((1+\log B)^2)$ tensor factors, but their factorial entries may have exponentially many bits compared with $\log B$. It is a mathematical comparison of information and inequalities. It gives no efficient algorithm and no independent proof of (22). The common arithmetic estimate on these **pairs** remains the essential additional input.

**Review handoff.** Check clipping with the lower identity block, the two weights $e_v f_v/d$ and $f_v/d$, and the direction of the rounding error. See the [independent calculations, partial Lean checks and exact reduction of factorial entries](ladderchecks.md).

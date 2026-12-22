# Eliminating both errors from frequent sign patterns

[Statement](short.md) · [First half and constants](shortproof.md) · [Checks](shortchecks.md)

Use the notation of the first half.

## 1 · A finite alternative for signs

For any set of patterns $P\subseteq\{\pm1\}^m$, one of the following holds.

* There is a vector $c$ with $\sigma\cdot c=1$ for every $\sigma\in P$ and each $|c_\nu|\le m!$.
* At most $s=m+1$ patterns $\sigma_i$ in $P$ have an integer relation $\sum_i\lambda_i\sigma_i=0$ with $\sum_i\lambda_i\ne0$ and $\sum_i|\lambda_i|\le C=s!$.

Indeed take a row basis of $P$ of size $j\le m$ and $j$ columns giving an invertible submatrix. Solve on these columns, setting the other coordinates to zero. Cramer's rule gives the first size bound by the determinant expansion and a nonzero integer denominator. If a further pattern fails, express its row using the basis. Clearing the determinant on the same columns gives $j+1$ integer coefficients of size at most $j!$ each. They cannot sum to zero because that would give the missing equation. The empty system permits $c=0$. The alternatives are mutually exclusive.

## 2 · Why the second alternative is impossible

Fix a column $y$. For its sign pattern $\sigma(x)=(H_\nu(x,y))_\nu$, take $P$ to consist of patterns occurring on at least $\delta|X|$ rows in $X$. Choose one row $x_*\in X$. For each pattern in the second alternative, write $T_i$ for its occurrence set. The lemma gives $1\le j_i\le R$ and integer coefficients $n_{ix}$ with

$$
 j_i u_{x_*}=\sum_{x\in T_i} n_{ix}u_x,\qquad
 \sum_{x\in T_i}|n_{ix}|\le R.
$$

The first coordinate forces $\sum_x n_{ix}=j_i$. Sum the equations at these rows with these integer weights. The **same** vector $t=(a_\nu(x_*)b_\nu(y))_\nu$ now appears in each equation,

$$
 j_i(1-\sigma_i\cdot t)= M Z_i+E_i,\qquad
 Z_i\in\mathbb Z,\quad |E_i|\le R\,2^{-n}.
$$

Divide by $j_i$ and take the integer relation. The resulting integer $d=\sum_i\lambda_i$ satisfies

$$
 1\le |d|\le C,\qquad
 \left|d-M\sum_i\frac{\lambda_i Z_i}{j_i}\right|\le C R\,2^{-n}\le\frac12.
$$

The rational sum is nonzero and has denominator at most $\prod_i j_i\le R^s$. Therefore $M$ times its magnitude is at least $M/R^s\ge 2C$, contradicting the upper bound $C+1/2$. Only the patterns of one short inconsistent subsystem would have to be combined. Taking the product over all $2^m$ possible patterns would give a much weaker estimate.

## 3 · Orthogonality finishes the proof

In each column choose $c(y)$ from the first alternative. Then $\sum_\nu c_\nu(y)H_\nu(x,y)=1$ on all but at most $2^m\delta|X|$ rows. On the exceptions the value is at least $-m\,m!\ge-C$. Its sum down $X$ is at least $|X|/2$ by the choice of $\delta$.

For each label the rows are orthogonal with squared norm $N$. Thus

$$
 \sum_y\left(\sum_{x\in X} H_\nu(x,y)\right)^2=N|X|.
$$

Sum over the columns. By Cauchy–Schwarz and $|c_\nu(y)|\le m!$,

$$
 \frac{N|X|}{2}\le\sum_{\nu,y}c_\nu(y)\sum_{x\in X}H_\nu(x,y)
 \le m\,m!\,N\sqrt{|X|}\le C N\sqrt{|X|}.
$$

This forces $|X|\le4C^2$, contradicting the first half.

## 4 · Boundary checks

Large patterns need not agree on the original real coefficients. The new bounded vector is chosen separately in each column. The conclusion that the frequent sign equations are **exactly** consistent uses the small integer relation, the common first coordinate, the finite denominator product and both error estimates. If $1=Mz+e$ is allowed with $z=0,e=1$, the zero tensor would pass the error test. If $M=1$, take $z=1,e=0$. If all the sign arrays are constant $+1$, one label suffices even for exact equality. In that case the last orthogonality identity fails for $|X|>1$.

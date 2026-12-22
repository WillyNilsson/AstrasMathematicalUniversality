# A polynomial test with a positive diagonal

[Statement](exact.md) · [Formal scope](exactchecks.md)

Write $a(x)=(a_s(x))_s$ and similarly $b(y)$. The product $\odot$ below is entrywise.

## 1 · Common sign readings on selected entries

In column $y$ choose the set

$$
 G_y=\{\sigma\in\{\pm1\}^m:\ \sigma\cdot(a(y)\odot b(y))=1\}.
$$

It contains the actual sign pattern at $(y,y)$. Choose $c(y)$ with $|c_s(y)|\le m!$ and $\sigma\cdot c(y)=1$ on $G_y$. Indeed this system is consistent. Keep a basis of its columns and then independent rows of the restricted system forming an invertible square. With $j$ columns retained, the nonzero integer determinant has absolute value at least one and each replacement determinant has absolute value at most $j!$. Extend the solution by zero. The [column selection](lean/V88/ExactBasis.lean) is essential for preserving consistency.

Define

$$
 P_y(t)=\prod_{\sigma\notin G_y}
   \left(1-\sum_s\sigma_s b_s(y)t_s\right)^2,\qquad
 F_{xy}=P_y(a(x)).
$$

Then $F\ge0$ entrywise, $F_{yy}>0$, and wherever $F_{xy}\ne0$,

$$
 \sum_s H_s(x,y)c_s(y)=1.
$$

Indeed if the actual sign pattern were outside $G_y$ its own factor would vanish by the starting equality. Each exponent in $P_y$ is less than $2^{m+1}$ because $G_y$ is nonempty. Expanding in the **common row variables** $a(x)$ gives a sum of at most $R=(2^{m+1})^m$ separated terms over all columns. Arbitrary dependence of the coefficients on $y$ is harmless. In particular $\operatorname{rank}F\le R$.

## 2 · Balancing without assuming an exact scaling

For any $q>1$ there are positive row and column scalings of $F$ giving a matrix $A$ with every row sum one and every column sum at most $q$. For $v_y>0$ put

$$
 r_x=\sum_y F_{xy}v_y,\quad A_{xy}=F_{xy}v_y/r_x,\quad
 D(v)=\frac{\prod_x r_x}{\prod_y v_y}\ \ge\ \prod_x F_{xx}>0.
$$

Take $d=(q-1)/(2q)$ and $\alpha=(1-d)(1+dq)=1+(q-1)^2/(4q)>1$. Choose $v$ with $D(v)<\alpha\inf D$. If column $j$ has sum at least $q$, replace just $v_j$ by $(1-d)v_j$. Then

$$
 \frac{D(v')}{D(v)}=\frac{\prod_x(1-d A_{xj})}{1-d}\le\frac{1}{\alpha}.
$$

To see the inequality, multiply each factor $1-p_x$ by $1+p_x$ with $p_x=dA_{xj}\in[0,1]$ and use $\prod_x(1+p_x)\ge1+\sum_xp_x$. This contradicts the infimum. The scaled matrix has the same support and rank bound as $F$. No attainment is used. Already the matrix with rows $(1,1)$ and $(0,1)$ cannot have every row and column sum exactly one after positive diagonal scaling.

## 3 · Measuring the cost

For any real vector $u$, weighted Cauchy–Schwarz gives

$$
 \sum_y\left(\sum_x u_x A_{xy}\right)^2
 \le q \sum_{x,y}u_x^2 A_{xy}=q\sum_x u_x^2.
$$

For $B_s(x,y)=H_s(x,y)c_s(y)$ the corresponding bound is $(m!)^2N\sum_xu_x^2$ by orthogonality. If a matrix $A$ has rank at most $R$, its entrywise pairing with $B$ has absolute value at most $R\|A\|_{\rm op}\|B\|_{\rm op}$. Expand on an orthonormal basis for the image of $A$ and apply Cauchy–Schwarz to each paired row. The [Lean proof](lean/V88/ExactRank.lean) instead removes one row function at a time by orthogonal projection, allowing zero or dependent functions.

The support condition gives

$$
 N=\sum_{x,y} A_{xy}=\sum_s\langle A,B_s\rangle
 \le m R\,m!\,\sqrt{qN}.
$$

Thus $N\le q(m R\,m!)^2$ for every $q>1$. Let $q$ decrease to one. This proves the claimed finite bound.

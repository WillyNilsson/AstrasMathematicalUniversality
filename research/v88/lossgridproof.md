# V88 · Finding a common row without a separation bound

[Statement and reconstruction](lossgrid.md) · [Choosing a class](markers.md) · [Formal scope](lossgridchecks.md)

## 1 · Why the minimum has at most $q$ affine terms

For each local price $P$ of finite baseline loss on $B=\bigotimes_j E(C_j)$ the [simultaneous trace calculation](tracegapblock.md) gives at least one $z$ with **all** the perturbation losses equal to
$$
      D_P(B)+\ell\sum_{j,t}m_{jt}A_{z,jt}.
$$
Finiteness on this product is equivalent to finiteness on every factor and is unchanged by any of the scalar perturbations. Every $z$ occurs by [the one-place argument](tracegapcover.md), in the sense that all its responses occur. Take $\beta_z$ to be the infimum of $D_P(B)/\ell$ among prices giving those responses. The sets can overlap. Then
$$
          \boxed{F(m)=\min_{z\in Z}\left(\beta_z+\sum_{j,t}m_{jt}A_{z,jt}\right).}     \tag{57}
$$
This uses finiteness of $Z$ and does not assume attainment on the smaller sets. Only the costs at a common price are added. The $\beta_z$ can depend on the family and on $B$.

## 2 · An abstract certificate

Consider $q\ge1$ affine functions $L_p(x)=\beta_p+s_p\cdot x$ on a positive finite number $d$ of coordinates. Let $F=\min_p L_p$ and $r_i(x)=F(x+e_i)-F(x)$. Suppose every slope vector sums to the same $b$. For any minimizing row $p$ at $x$,
$$
        r_i(x)\le s_{pi},\qquad \sum_i |s_{pi}-r_i(x)|=b-\sum_i r_i(x).
$$
Hence equality of the total to $b$ certifies every coordinate of the **same** row, even when there were ties. A partition into blocks of fixed mass gives the same error identity on each block. Monotonicity of $F$ for nonnegative slopes gives nonnegativity of the increments.

A failed test is possible. Take two rows $(1/4,3/4)$ and $(3/4,1/4)$ with both intercepts zero. At $x=0$ the two increments give $(1/4,1/4)$, which is neither row. Their total deficit of $1/2$ detects exactly the error. This is a finite model of the numerical issue.

## 3 · Why a bounded box always succeeds

For each ordered pair $p\ne r$ choose a coordinate $i(p,r)$ maximizing $s_{pi}-s_{ri}$. If the test fails at $x$, take a minimizing row $p$. At some unit step $j$ its continuation is strictly beaten by some $r$. Thus
$$
 0\le L_r(x)-L_p(x)< s_{pj}-s_{rj}\le s_{pi}-s_{ri}\qquad (i=i(p,r)).
$$
The last difference is strictly positive. Along any integer line in direction $i$ the middle affine difference drops by exactly $s_{pi}-s_{ri}$ in each step. The half-open interval above contains at most one value along that line. In a box of side $R$, the pair can account for at most $R^{d-1}$ failures. Summing over the $q(q-1)$ ordered pairs gives
$$
           \#\{\text{failures}\}\le q(q-1) R^{d-1}.
$$
Take $R=q(q-1)+1$ to get at least one successful base. This proof includes coinciding slopes and arbitrarily small differences. The Lean proof encodes a failure and an extra digit by its ordered pair and the base point with that digit overwriting the selected coordinate. Injectivity yields the same bound in the case of a covered box, sufficient for existence.

For independent uniform trials in side $2q(q-1)+1$, the chance of failing $n$ times is at most $2^{-n}$. This is an option for exact evaluations with deterministic certification of the answer. It counts calls to $F$, and does not estimate the cost of computing $D$, constructing the tensors or comparing real numbers for equality.

## 4 · Applying the certificate

In (57) use $d=bq$ coordinates. Every row has total $b$ and each tensor block has total one. Therefore the abstract certificate gives precisely [§2 of the statement](lossgrid.md). The argument on the integer box applies to the actual observations because all the required scalar patterns are realized over $L$ by CRT and their traces belong to $K$. There is no need to identify the affine terms before making the finite list of queries.

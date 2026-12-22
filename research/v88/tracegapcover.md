# V88 · The height bound forces every orbit to occur

[Statement](tracegap.md) · [Block calculation](tracegapblock.md) · [Checks](tracegapchecks.md)

## 1 · What is forced by the one-place bound

For **each finite list** $C_i$ as in (53) and each $z_0\in Z$ there exists a $P$ with finite losses on the entire list whose responses (55) are exactly those for $z_0$. Only (49) is needed in addition to the local and ordinary hypotheses.

Let $O=Jz_0$ and $q=1-|O|/|Z|<1$. The weights in (55) satisfy $a_{j\tau}=a_\tau$ for $j\in J$. Consequently each scalar response is constant on a $J$-orbit of $z$. If $O=Z$, use (49) on the product of the baseline traces and product additivity of $D_P$ to get the assertion.

Otherwise choose an integral $L$-tensor $C_*$ of positive width with
$$
          h(C_*)>h(\tau C_*)\qquad(\tau\notin J).
$$
This is the separating product used in [field laws §4](fieldlaws.md), following [Rodgers R2 Lemma 4.4][r4]. Distinguish each pair of distinct conjugate functions on one input. A product with positive integer multiplicities outside finitely many proper hyperplanes separates all their values, and taking a maximizing conjugate and clearing denominators gives $C_*$. The strict gap excludes zero width.

Choose a fixed power $T=C_*^m$ such that $\alpha=\sum_{\tau\in J}a_\tau(T)>q$. This is possible since the width does not grow with the power. Use $U=Z\setminus O$ and $b$ with the corresponding divisibilities in [the statement](tracegap.md). For $z\notin O$,
$$
                       s_z(T,U)\ge \alpha.
$$
Write $B=\bigotimes_i E(C_i)$. For every $k\ge 1$ choose $0\ne u_k$ in the ideal
$$
           \mathfrak a_k=\prod_{t\notin O}\mathfrak p_t^{k e(t/v)}\subset O_L
$$
with $\log|u_k|_a\le k n_v\ell q+O_L(1)$ at **every** infinite embedding $a$ of $L$. Indeed $[L:\mathbb Q]^{-1}\log|O_L/\mathfrak a_k|=k\ell\sum_{t\notin O} n_t=k\ell n_v q$ by Galois symmetry. The real and complex boxes of this common log radius plus a field constant have volume greater than $2^{[L:\mathbb Q]}$ times the covolume of the ideal lattice. Apply Minkowski as in [the window argument](window.md). The bound on the trace entries gives
$$
             A_K(B\otimes E(u_k T))\le k n_v\ell q+O_{B,T,L,e}(1).
$$
Here $e$ denotes the fixed basis and $T$ was fixed **before** $k$.

Apply (49) to this product and take an optimizing $P$. The element $u_k/b^k$ is integral at every place over $v$. Using its multiplication matrix on a single tag gives
$$
          D_P(E(u_k T))\ge D_P(E(b^k T)).
$$
The ordinary costs coincide. Extra divisibility in $u_k$ can only help this lower bound. Thus $P$ has finite loss on $E(T)$ and every $E(C_i)$. Apply (53) and (55) to this list together. A choice $z$ outside $O$ would force
$$
          k n_v\ell\alpha\le n_v D(B\otimes E(u_k T))
                              \le k n_v\ell q+O_{B,T,L,e}(1)
$$
by nonnegativity on the other factors. This fails at large $k$. A choice in $O$ gives the responses for $z_0$ on the entire list. This does not select one $P$ of finite loss on an infinite catalogue.

## 2 · Two optimizations and a joint optimization

On the prices with finite loss $d_P=D_P(E(C))$, (55) gives respectively
$$
           d_P+k\ell s_z,\qquad d_P+k\ell(1-s_z),\qquad 2d_P+k\ell .
$$
The excluded prices have infinite loss on each of the three tests. The last expression gives the first equality of (50). Minimizing the two individual expressions gives $G_k\ge 0$, and the separate lower bounds from $d_P\ge D(X)$ and $s_-\le s_z\le s_+$ give the upper bound in (50).

The possible slopes form a finite set and §1 realizes them all. For a finite bound at every $k$ take any $P_-,P_+$ realizing the two extreme slopes on this input. Then
$$
      k\ell(s_+-s_-)-(d_{P_-}+d_{P_+}-2D(X))\le G_k .
$$
Eventually each optimizer must use its best slope, since $d_P\ge 0$ and a fixed finite intercept is available at that slope. An optimizer then has the least intercept there. This gives exact affine tails and (51) without assuming continuity of the label $z$ or attainment of arbitrary conditional infima.

## 3 · The alternatives

If $J$ acts transitively on $Z$, all slopes agree by §1. Otherwise use $U=O$ for one proper orbit, $C=C_*^m$ and $\alpha_m=\sum_{\tau\in J}a_\tau(C)$. For $z\in O$ the slope is at least $\alpha_m$. For $z$ outside $O$ it is at most $1-\alpha_m$. For the minimum strict gap $\gamma$ of $C_*$ outside $J$,
$$
     1\ge s_+-s_-\ge 2\alpha_m-1\ge
          1-2\frac{|\Gamma|-|J|}{|J|}\exp(-m\gamma/W).
$$
This proves the dichotomy by taking $k\to\infty$ at fixed $m$ first. No uniformity of the affine-tail threshold in $m$ is used. Nor is the existence of a separating $C_*$ assumed when all extensions agree.

[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md

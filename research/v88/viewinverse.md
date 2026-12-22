# V88 · Constructing the stable inverse

[Theorem](threeviews.md) · [Sharpness](viewlimit.md) · [Lean and integer checks](viewchecks.md)

## 1 · One partner per map

Embed $\overline K$ in $\mathbb C$. Regard a summable list as mass on the sphere, extended by zero as needed. For each of the $k$ rational centers $c$ put
$$
 f_c(z)=(z-c)+(z-c)^{-1},\qquad \sigma_c(z)=c+(z-c)^{-1}.
$$
The second map exchanges $c,\infty$ and is an involution. Two points have the same $f_c$ value exactly when equal or exchanged by $\sigma_c$. The two branch values are $-2,2$ since the fixed points are $c\pm1$. By [equation (7)](changes.md), subtracting $1/2$ at each branch value gives the corrected list $t_c=(f_c)_*\mu/2$. In particular for $x$ outside the closed unit disk at $c$, including infinity,
$$
 2t_c(f_c(x))=\mu(x)+\mu(\sigma_c(x)).
 \tag{15}
$$
This uses only distinct roots. The algorithm never applies (15) at a branch point.

The closed disks are disjoint by separation. The map $f_c$ is injective on its exterior, and $\sigma_c$ takes the exterior strictly inside the disk. If we use only exterior centers for each $x$, two facts follow.

1. An output entry $(c,f_c(x))$ is used for at most one $x$.
2. A partner $\sigma_c(x)$ is used for at most one pair $(c,x)$. Its disk identifies $c$, then the involution identifies $x$.

These give two absolute-sum bounds with no dependence on the number of input marks.

## 2 · Equal weights and the algorithm

Take $k\ge3$, $b=k-1$. At each $x$ remove its disk's center if there is one, otherwise remove a fixed default center. Write $J_x$ for the remaining $b$ centers. On lists indexed by all output coordinates and by sphere points respectively define
$$
 (Lt)(x)=\frac{2}{b}\sum_{c\in J_x}t_c(f_c(x)),\qquad
 (Pw)(x)=\frac1b\sum_{c\in J_x} w(\sigma_c(x)).
$$
The two facts above give $\|L\|\le 2/b$ and $\|P\|\le1/b$ on the respective $\ell^1$ spaces. Equation (15) gives $Lt=\mu+P\mu$. The inverse is computed by
$$
 u_0=0,\qquad u_{n+1}=Lt-Pu_n .
 \tag{16}
$$
For any absolutely summable signed data this converges in $\ell^1$ to the unique solution $u=Lt-Pu$. Starting from zero gives $\|u_n-u\|_1\le b^{-n}\|u\|_1$. With exact data, $u=\mu$. For two arbitrary lists of readings $t,t'$,
$$
 \|u-u'\|_1\le\frac{2}{b-1}\sum_c\|t_c-t'_c\|_1.
$$
This proves the lower estimate in (13) for unit weights. [The infinite-dimensional proof in Lean](lean/V88/MassInverse.lean) uses the contraction theorem. [The actual centers](lean/V88/DiskFamily.lean) give the required grouping operators on the whole sphere. Unused output coordinates outside the chosen centers may be extended by zero.

The construction uses an embedding into $\mathbb C$. For exact arithmetic data the recovered mass is the original Galois-invariant mass by uniqueness. For noisy data one may restrict to algebraic points and average within each finite Galois orbit. This projection has norm at most one and fixes the true data. The algorithm alone does not ensure nonnegativity or certify that the supplied output lists have a common origin.

## 3 · Unequal weights

Index the centers with descending weights $w_1,\ldots,w_k$. Put $B=\sum_{i\ge3} w_i$. For a direct proof of (13), write $s=\mu-\nu$, $M=\|s\|_1$ and $m_i$ for absolute mass inside the $i$th closed disk. Separate the exterior mass, on which $f_i$ is injective, from the rest. The triangle inequality gives
$$
 \|(f_i)_*s\|_1\ge M-2m_i,\qquad \sum_i m_i\le M .
$$
Clip the largest weight down to $W=w_2$, retaining all other weights. The clipped sum of weights is $2W+B$ and each is at most $W$. Therefore the original weighted sum of raw norms is at least $(2W+B)M-2WM=BM$. The normalized output difference is one half the raw pushforward. This is the lower bound. If $B=0$ it asserts only nonnegativity.

For a matching **weighted inverse** when $B>0$, write $\beta_i=\min(w_i,W)$, $b'=W+B$. At every $x$ the exterior centers have total clipped weight at least $b'$. Multiply their weights by the common factor $b'$ divided by that total, giving $a_i(x)\in[0,\beta_i]$ summing to $b'$ and zero on non-exterior centers. In (16) replace the sums by sums weighted with $a_i(x)$ and the denominator $b$ by $b'$. Then
$$
 \|Lt\|_1\le\frac{2}{b'}\sum_i w_i\|t_i\|_1,\qquad
 \|P\|\le\frac{W}{b'}<1 .
$$
Thus the inverse has error multiplier at most $2/B$. This weighted algorithm is a hand extension of the equal-weight formal proof.

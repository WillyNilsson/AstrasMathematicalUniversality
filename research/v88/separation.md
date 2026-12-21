# V88 · The same perimeters distinguish global choices

**Status.** Hand theorem under [the binary extraction hypothesis](extraction.md) for the homogeneous rational flat whose value is being recovered. No arithmetic estimate enters. One fixed orientation and absolute-sum cap suffice.

## 1 · An order test

Let $\mathcal P_N$ be all nonzero integral binary arrays on the regular square perimeter in [perimeter §1](perimeter.md), with $\|X\|_1\le 2^{N-1}$, $N=4m$. Let $H$ and a nonempty family $\mathcal G$ consist of homogeneous rational flats. No common choice of local prices is involved. Write
$$
 D_N(H,\mathcal G)=\max_{X\in\mathcal P_N}
 \left(H_N(X)-\sup_{G\in\mathcal G}G_N(X)\right).
$$
A single basis vector gives zero. The supremum over $\mathcal G$ is just a pointwise upper bound and need not be a flat.

**Claim.** Either $H(T)\le\sup_{G\in\mathcal G}G(T)$ on every rational placed tensor, or for some $\varepsilon>0$ one has $D_N(H,\mathcal G)\ge\varepsilon N$ for all sufficiently large multiples of four. In the first case $D_N=0$ at every size.

In particular, two homogeneous rational geometries $H,G$ agree everywhere if and only if
$$
 \liminf_{m\to\infty}\ \frac1{4m}
 \max_{X\in\mathcal P_{4m}}|H_{4m}(X)-G_{4m}(X)|=0.
$$
This criterion is tolerant of errors $o(N)$ on the *whole* test set. Sampling an easy subset gives no such inference.

## 2 · Proof

Suppose $H(T)-\sup_G G(T)>0$. Clear rational coefficients and approximate the positions by rational points. The movement bound is uniform over the family on this fixed format. Scale all positions to integer vectors as in [perimeter §2](perimeter.md), so a gap $\Delta>0$ remains. Width is positive, since scalar arrays and single-site arrays have common value. Write $a=\log_2\|T\|_1$, take $\alpha=a+1$ and use the square of $M=T_0^2$ translates in [perimeter §3](perimeter.md).

Apply binary extraction at **$H$ alone** with loss $M\Delta/4$. For each positive multiple $\nu$ of the successful power, repeat its masks. There is no need to choose signs. For $D=\nu M$ the resulting nonzero exterior array $U$ satisfies
$$
 H(U)\ge D(H(T)-\Delta/4),\qquad
 G(U)\le DG(T)\quad(G\in\mathcal G),\qquad
 \|U\|_1\le\|T\|_1^D.
$$
Every upper bound uses exactly the same masks. The first collection of upper bounds follows by local restriction and translation invariance. The entrywise sum cannot increase by summing internal indices with zero-one masks. There is no exchange of an infimum with a tensor power.

Take $T_0$ large enough that the two movement losses in [perimeter (8)](perimeter.md) together cost at most $\Delta D/4$, and $\alpha T_0/4>P_0+1$ for the bin capacity there. Keep $T_0$ fixed. For $N=4m$ choose $\nu$ rounded down to a multiple of the extraction power exactly as in perimeter §5. Since $N/D\to\alpha$, there is room for the bits and $aD\le N-1$ eventually. Packing gives the same $X\in\mathcal P_N$ for all choices in the family. By homogeneity
$$
 H_N(X)-\sup_G G_N(X)\ge\Delta D/(2T_0).
$$
The quotient of this lower bound by $N$ tends to $\Delta/(2T_0\alpha)>0$. This proves the claim. The proof uses the freedom to choose the starting size after the original witness of strict inequality.

## 3 · Why agreement on the arithmetic criterion is weaker

A shared positive answer to the [arithmetic test](perimeter.md) would bound two *different* maxima of congruence losses. It gives no direct bound on the maximum of the price differences in §1. Conversely if $H,G$ agree on the rational geometry, the arithmetic test necessarily has the same outcome. Extending equality to a fixed algebraic input can require a common Galois substitution as in [comparison §3](comparison.md).

For example let $\mathcal G$ be any nonempty collection of arithmetically good homogeneous flats lying pointwise below $H$. If $D_N(H,\mathcal G)=o(N)$ along an unbounded subsequence, §1 implies $H(T)=\sup_G G(T)$ everywhere. Then $H$ is in the pointwise closure of $\mathcal G$. To approximate on a finite list of nonzero tensors, take their product after adjoining trivial legs. Approximate $H$ on that product by one member of the family. Its total nonnegative deficit is the sum of the individual deficits. Each is therefore as small as requested. The fixed-prime inequality is closed pointwise, so $H$ inherits it. This is a sufficient condition. We have no proof of the required density or that the pointwise supremum of arbitrary good flats is a geometry.

Inspecting actual prices on growing binary configurations would thus test equality and the arithmetic law separately. The principal remaining obstacle is controlling these maxima without a formula for the values.

# V88 · Exact operations up to the cyclotomic valuation

[Statement](alphabet.md) · [Single readings](oneletter.md) · [Layers](levels.md)

There is one full record at each position of a nonempty finite list $X$, and a list $\mathcal L$ of the other reports (1) from [alphabet](alphabet.md). Denote the price of this extension of (2) by $\Phi(X;\mathcal L)$ and set
$$
 R(X;\mathcal L)=\Phi(X;\mathcal L)-r\log p\,W(X).
$$

## 1 · Local operations

The $p-1$ factors $1-\zeta^d$ with $d\ne0$ multiply to $p$, and their ratios to $\pi$ are units by the geometric series and its inverse with exponent $d^{-1}\bmod p$. Thus $c$ is as stated. Put $D(d)=(\zeta^d-1)/\pi$. The $D(d)$ are integral with pairwise unit differences, so the matrix of powers has unit determinant up to sign. This proves the assertion at $t=0$. At $u=\pi$ the columns are powers of $\zeta^d-1$ and ordinary binomial changes of basis in both directions give the Fourier columns. Replacing $u$ by another multiplier of the same absolute value acts by an invertible integral diagonal. Increasing $t$ gives an integral diagonal in the forward direction.

Write $w(d)=uD(d)$. For all $d,b\in\mathbb F_p$,
$$
 w(d+b)=w(d)+w(b)+(\pi/u)w(d)w(b).
\tag{1}
$$
This operation uses an integral coefficient **up to and including** the score ceiling. Moreover, every power of $w$ reduces to an integral combination of $1,w,\ldots,w^{p-1}$ by the monic polynomial $\prod_{d\in\mathbb F_p}(T-w(d))$. Pointwise polynomial operations on coordinates thus give actual integral linear maps on a product of the column vectors, after reducing in each variable.

Consequently any report can be discarded by its first coordinate, copied, and used to form any number of linear combinations of reports at a common position and score. This includes subtraction by repeated addition. The transformations $(d,b)\mapsto(d,b\pm d)$ act in both directions on the relevant product columns. A full record supplies any of its linear reports at the same position. An identically zero form contributes a constant unit vector.

## 2 · Diminishing returns and the angular decomposition

All of [attachments §§1–3](attachments.md) applies with $x\in\mathbb F_p^r$, $k=r\log p$, no new seeds and new items given by the reports. Here are the details that change.

* Every increment is nonnegative by discarding. Repeated items are free by the copy operation. An item mixed on $x+x'$ is interchangeable with the item on $x$ when the full $x'$ is available at its position.
* When changing $x'$ to $z-x$, each matched reading on $z-x$ becomes the same reading on $z$ by the local operation just proved. The whole vector of full readings is handled by the ordinary permutation. Thus the product and interval argument gives diminishing returns even when the forms are dependent.
* The upper comparison for extrusion uses full readings at the report positions and the lower comparison drops every report. As in [attachments §3](attachments.md), the price of translating the entire list to the vertices of a zonotope with one common $x$ increases by $k$ times its width.

For a regular even polygon with vertex $b$, normal arc $\Gamma_b$, central unit normal $e_b$ and vertex set $P_0$, use $K_b=P_0-b$. The argument in [anglesplit §§1–2](anglesplit.md) now gives
$$
 I_b(X;\mathcal L)=\lim_{T\to\infty}R(X+T K_b;\mathcal L),
 \qquad R(X;\mathcal L)=\sum_b I_b(X;\mathcal L).
\tag{2}
$$
For the comparison of the sum of separate gains with their joint gain, supply each translated **block** of reports by the block of full readings at their translated positions. In the integral of [anglesplit §1](anglesplit.md) replace $u\cdot y$ by the support function of the whole list of report positions. The same dominated convergence proof applies. This also bounds the sector value by $k\int_{\Gamma_b}(h_Y-h_X)_+\,d\sigma$, where $Y$ is the list of report positions and $d\sigma=d\theta/2$.

## 3 · Interpolating a score and a position simultaneously

Fix the old list and adjoin one report with variable position $y$ and score $t$. Its increment is jointly convex on available pairs, with the inequality interpreted when all three scores occur. Indeed, take the $m$th power and split the new leg by **total degree** $d$ between $0$ and $m(p-1)$. Write $A_{m,d}$ for the sector with the new multiplier set to $1$, omitting zero sectors. Integral projection onto each sector and the ordinary sum inequality give
$$
 0\le \Phi_{\rm new}(y,t)
    - \max_d \left(P(A_{m,d};y)/m-dt/m\right)
 \le W_{\rm all}(y)\log(1+m(p-1))/m .
\tag{3}
$$
Each term in that maximum is jointly convex by placement convexity at fixed entries. Take the limit at the three points in a convexity inequality. This proves the claim without any uniformity in the size of the old list. It also gives a $(p-1)$-Lipschitz bound in $t$, sufficient for taking score limits after isometric field extension.

In particular, given a report at $z$ with score $c$, a full record at $b$ and $0<t\le c$, the report of the same form at
$$
 y=(1-t/c)b+(t/c)z
\tag{4}
$$
with score $t$ costs zero **in the presence of these old items and any others**. At the two endpoints it is free and the gain is nonnegative. Free here means equality of prices. We only use this equality with all old items retained.

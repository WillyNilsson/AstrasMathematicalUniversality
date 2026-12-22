# V88 · Exactly how many initial eigenvalues can stay unchanged?

[Application to positive mixtures](positive.md) · [The spectra](threespectra.md) · [Formal scope](mixchecks.md)

Fix $m+1\ge k\ge1$ distinct **positive** projective points $[a_i:b_i]$. Let $B_i$ be a nonzero vector of changes, allowed to have both signs. At cut $J$, write $d_J$ for the number of initial indices $s=0,1,\ldots$ where $\sum_i B_i Q_{J,s}(a_i,b_i)=0$, stopping at the first discrepancy. Then
$$
 \boxed{d_1+d_2+d_3\le k-1.}
$$
Every specified split of $k-1$ is attained by a unique change up to scale, with no vanishing component. For rational points it may be taken integral. More generally the matrix of any three prefixes of lengths $r,u,v$ (each at most $m+1$) has rank $\min(k,r+u+v)$.

## 1 · One polynomial and three locations

Set $x_i=b_i/a_i-1>-1$ and $w_i=B_i a_i^m$. Form the polynomial
$$
 F(T)=\sum_i w_i(1+x_iT)^m=\sum_i B_i\big((1-T)a_i+Tb_i\big)^m.
$$
The three values $t=0,1,1/2$ correspond to $a,b,c/2$ respectively. Put $A=1+tx$ and $z=x/A$. In the eigenvalue formula $Q=M^{m-s}\sum_j\binom{s}j^2 X^{s-j}Y^j$, $Y-X=M$. The normalized expressions are as follows.

| Cut | $t$ | $M/a$ | $X/M=\alpha+\beta z$ |
|---|---|---|---|
| 1 | $0$ | $A$ | $1+z$ |
| 2 | $1$ | $A$ | $1-z$ |
| 3 | $1/2$ | $2A$ | $-1/2+z/4$ |

All denominators are nonzero. After removing $2^m$ from the third cut, a row applied to the changes is
$$
 \sum_i w_i A_i^m P_s(z_i),\qquad
 P_s(z)=\sum_{j=0}^s\binom{s}j^2(\alpha+\beta z)^{s-j}
                  (1+\alpha+\beta z)^j.
$$
Each polynomial has degree exactly $s$, with leading coefficient $\beta^s\binom{2s}s\ne0$. Thus the first $d$ rows vanish precisely when the moments of $z^j$ with weights $w_i A_i^m$ vanish for $0\le j<d$. The coefficient of $(T-t)^j$ in $F$ is exactly that moment times $\binom mj$. Therefore the three prefix lengths are the multiplicities of the zeros at $0,1,1/2$, using multiplicity zero at a nonroot.

## 2 · Zero count including repeated zeros and endpoints

A nonzero choice of weights on $l\le m+1$ distinct nodes gives a nonzero polynomial with at most $l-1$ zeros counted with multiplicity on the entire closed unit interval. Here $l$ counts nonzero weights.

For one node the power is nonvanishing. Otherwise $m\ge1$. Choose one node $y$. Divide by $(1+yT)^m$, positive on this interval. Differentiating gives numerator
$$
 (1+yT) F'(T)-m y F(T)
 =m\sum_{x_i\ne y} w_i(x_i-y)(1+x_iT)^{m-1}
$$
over $(1+yT)^{m+1}$. The numerator is nonzero and has at most $l-2$ zeros by induction, so $F$ cannot be identically zero. Between each pair of successive distinct zeros the derivative of the quotient has a zero by Rolle. At a root of multiplicity $h$ the numerator retains multiplicity at least $h-1$. This gives the stated bound. See [DivisionRolle](lean/V88/DivisionRolle.lean), [PositiveRays](lean/V88/PositiveRays.lean), [RayMoments](lean/V88/RayMoments.lean) and [RayChannel](lean/V88/RayChannel.lean).

## 3 · Sharpness

Whenever $r+u+v=k$, the square matrix of these rows has trivial kernel by the bound just proved, even if some proposed weights vanish. A shorter choice can be extended to $k$ rows and a longer one restricted to $k$. This proves the rank formula. With exactly $k-1$ rows the kernel is a line. Omitting any point with zero weight would contradict the bound with $l<k$, and one more zero at any cut would contradict it at $k$. Rational elimination gives the integral version.

In fact the weights at equality alternate in sign in increasing order of $b_i/a_i$. They are the signed maximal minors. After removing positive column factors all determinants before the alternating cofactor signs have the same strict sign since they vary continuously without vanishing on the connected domain of ordered distinct nodes. This last assertion concerns the **change** of weights. The final mixtures in [the application](positive.md) have strictly positive weights throughout.

The bound is on initial consecutive rows. It does not bound the number of scattered agreements. The parity split in [the two-point example](mirror.md) is a reason to keep the distinction.

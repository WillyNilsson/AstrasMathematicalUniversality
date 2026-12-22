# V88 · From one violation to every allowed budget

[Result](quadgrid.md) · [Examples](quadgridratio.md) · [Formal scope](quadgridchecks.md)

## 1 · Fix the small square once

If $F_0$ fails (Err), then (1) in [tolerance §1](tolerance.md) fails on a fixed rational square. This direction follows just from the scalar consequences there. Write $q$ for its alphabet, $u=\log q$, $\Delta=2\sqrt2$ and $D(q)=T+L+G$ with $G$ even integral. Keep the three letters in this order. Use $p_i=\exp((F_0(i)-4u)/\Delta)$ for nonzero letters, $p_i=0$ at zero, and let $v_i$ be the Frobenius norm divided by $q$.

As in [the three-letter proof §1](toleranceproof.md), choose cutoffs $a\in\mathbb R,\ b>0$ and $s>0$ so that at every length $N$ the Few mass with weights $v$ is at most $e^{-sN}$. There exist $z\ge0,y\le0$ with
$$
 e^{-az-by}(e^z p_0+p_1+e^y p_2)\le e^{-s}. \tag{23}
$$
This uses the strict violations and the elementary exponential tilts. There is no assumption of uniform slack across starting examples.

Take $m=2^k$ and $\ell\ge1$ independent layers of the $m$ by $m$ grid. Put $N=m^2\ell$, $Q=q^{m\ell}$. As in [the three-letter proof §2](toleranceproof.md) choose paired signed permutations once for all words. The discarded Few and High groups and retained Many group give
$$
 D(Q)=Y+E+V,\qquad
 \|E\|_\infty\le Qe^{-sN},\qquad V\in 2^{\lceil bN\rceil}\mathbb Z\ \text{entrywise}. \tag{24}
$$
The estimate for High comes from summing $T+L=D-G$ before contraction at the positions outside the prescribed set of high letters. The bound for Few uses the iterated second moment with two independently changed incoming coordinates. Both estimates hold with variable $m,\ell$. If $d$ clears all three input denominators and $M$ bounds the absolute values of the input entries and 1, then $d^N Y$ is integral with entries of size at most $(3q^2 M d)^N$. Indeed there are at most $3^N$ words and at most $q^{2N}$ paths for each fixed boundary assignment.

## 2 · Keep just two counts at each join

Choose $0<g<1$, $r=g/m$ and the translated grid of [deepproof §1](deepproof.md), including the exterior equality wires. Before contraction, at each cell sum the $\ell$-fold products grouped by the pair $(i,j)$ of counts of letters 0 and 2. At every higher node group by the same two totals for the whole rectangle. The sum for a parent pair is the sum of the products of the two child arrays over all splits of the pair. This is an exact identity even for differently changed cells. Only at the root retain $i\ge aN,\ j<bN$ and sum. This computes the same Many group as in (24).

For a leaf the value of the nonzero array at $(i,j)$ is at most
$$
 4r\ell u+r\Delta\,\big(\ell(az+by-s)-iz-jy\big). \tag{25}
$$
Indeed translation and convexity from coincident positions bound the cost of each word by $r\sum F_0(\text{letter})$. A sum costs at most the maximum plus the width $r\Delta$ times the log count. The nonzero products have the same weight because the two counts fix the third. Consequently the exponential of the excess over $4r\ell u$ divided by $r\Delta$ is at most the mass of this count class. Multiplying that mass by $e^{iz+jy}$ gives at most $(e^z p_0+p_1+e^y p_2)^\ell$. Apply (23). Throughout the induction skip zero sums and zero terms, even if the affine right side is negative.

At height $h$ there are $2^h$ cells. Alternate horizontal and vertical joins. The enclosing rectangle has half-perimeter at most $4r\,2^{\lceil h/2\rceil}$ as in [the tree estimate](deepproof.md). There are at most $(2^h\ell+1)^2$ possible splits for a fixed pair. For the last sum the same bound applies to the number of pairs. Since $\ell\ge1$,
$$
 \log(2^h\ell+1)\le(h+1)\log(\ell+1).
$$
Charge at most $2r\log(\ell+1) f_h$ at that node, where $f_h=4\,2^{\lceil h/2\rceil}(h+1)$. The affine parts in (25) add exactly under a split. Thus the bound at the node is (25) with $\ell$ in its main terms replaced by $2^h\ell$, plus $2r\log(\ell+1) B_h$ with $B_0=0$, $B_h=2B_{h-1}+f_h$. At the root $B_{2k}+f_{2k}\le52 m^2$. The tilt term $N(az+by)-iz-jy$ is nonpositive on every retained pair. The bound on the resulting nonzero internal sum is therefore
$$
 r m^2\big(\ell(4u-\Delta s)+104\log(\ell+1)\big). \tag{26}
$$
This is where a charge just at the outer width would lose a factor of order $m$.

## 3 · Boundary and choice of lengths

Fix $0<x<\Delta s/u$. Choose $g$ sufficiently small that $\delta=gx-2g^2/(3(1-g))>0$, decreasing $x$ first if necessary so $\delta<1$. Choose a positive integer $J$ so large that $4/J\le\delta/2$ and
$$
 x\ell u+104\log(\ell+1)\le\Delta s\ell\quad(\ell\ge J).
$$
Adding the exterior charge at most $m\ell u(4(1-g)+2g^2/(3(1-g)))$ to (26) gives $F_0(Y)\le(4-\delta)\log Q$ whenever $\ell\ge J$ and $Y\ne0$. All contractions after adding the boundary wires are local.

Take $H>0$ large enough that $H\ge 2u+\log(3q^2 M d)$. Thus the norm, including the factor $Q^2$ bounding the square root of the number of entries, is at most $e^{HN}$ after denominator clearing. For any target $P$ put $t=\log P$. We select $m,\ell$ such that
$$
 \ell\ge J,\qquad t\le m\ell u\le(1+1/J)t,\qquad
 \alpha A\le N\le A/H \tag{27}
$$
for one $\alpha>0$ throughout a window $Ct\le A\le t^2$.

Indeed set $K_*=J+4H/u^2$, $B=\lceil K_*t^2/A\rceil$. For $C\ge2 K_*u$ we have $J\le B\le 2K_*t^2/A$ and $Bu\le t$. Take the largest dyadic $m$ with $mBu\le t$, then $\ell=\lceil t/(mu)\rceil$. Hence $B\le\ell\le2B$ and $t\le m\ell u\le (1+1/B)t$. Squaring gives $t^2\le2Bu^2N$ and $Bu^2N\le4t^2$. This proves (27) with $\alpha=1/(4K_*u^2)$. In particular $(4-\delta)\log Q\le(4-\delta/2)t$.

## 4 · Losing every short reading

Put $\tau=\min(s,b\log 2)>0$, $\eta=\tau\alpha/3$. Increase $C$ to at least $12/(\tau\alpha)$. Restrict (24) to the same $P$ symbols on matching ends and write primes on the restrictions. Then $\|E'\|_\infty\le e^{2t-\tau N}$, and every nonzero algebraic integer in $2^{\lceil bN\rceil}O$ has house at least $e^{\tau N}$. Consequently $Y'$ is nonzero by a matching entry. Set $U=d^N Y'$. Scalar invariance, the restriction and (27) give the size and price conclusions of (22).

Let $h$ have entries in the integers of **any** number field, each of house at most $e^{\eta A}$, and $h\cdot U=0$. Then
$$
 h\cdot(D(P)-V')=h\cdot E'
$$
is integral with house at most $\exp(6t+\eta A-\tau N)<1$, so vanishes. Now $h\cdot D(P)$ belongs to $2^{\lceil bN\rceil}O$ and has house at most $\exp(4t+\eta A)<e^{\tau N}$, hence also vanishes. Both strict bounds follow from $\tau N\ge\tau\alpha A\ge12t$. The construction used rational entries throughout, so the same arrays apply to every ordinary extension. This proves (22) with $\epsilon=\delta/2$.

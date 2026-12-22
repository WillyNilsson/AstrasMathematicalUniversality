# V88 · The distance seen by rank measurements

[Three-view theorem](threeviews.md) · [Reading individual marks](readmarks.md)

For two finite-mass profiles over $K$, let $\mu,\nu$ denote their geometric **deficit** measures and put $s=\mu-\nu$. The rank observations (8) depend only on these measures. Set
$$
 \mathcal D(\mu,\nu)=
 \sup_{f\in K(t)\setminus K}(\deg f)|\rho_f(\mu)-\rho_f(\nu)|.
$$
Then
$$
 \boxed{\quad\mathcal D(\mu,\nu)=
 \max\left(\sum_x s(x)_+,\sum_x (-s(x))_+\right)
 =\tfrac12\left(\|s\|_1+\left|\sum_x s(x)\right|\right).\quad}
 \tag{14}
$$

The map-dependent ramification correction in (11) cancels in a difference. Thus
$$
 D(\rho_f(\nu)-\rho_f(\mu))
 = s(U)+\tau s(V)=(1-\tau)s(U)+\tau s(U\cup V)
$$
using the two finite preimage sets from [the discrepancy formula](allcovers.md). This is bounded by the total positive part of $s$. Conversely fix a finite set $I$ of closed points. The recovery maps of [equation (12)](readmarks.md) have $U\supseteq I$, and the mean of the corrected differences over $N<n\le2N$ tends to $s(I)$. Indeed the extra fibers are disjoint, so the sum of their absolute contributions is at most $\|s\|_1$. Taking $I$ inside the positive set and exhausting that set gives its mass. The positive set is a union of Galois orbits since $s$ is invariant. If the positive set is empty, the supremum of absolute differences is still bounded below by zero. Interchange the two measures and take the maximum to obtain (14). The directed formulation with a nonnegative test bound is in [SignedReading](lean/V88/SignedReading.lean).

All subsequent tests on an output under $f_i$ are tests using $g\circ f_i$ on the original sequence. In the output metric the degree factor is $\deg g$ alone. No common bound on the degrees is imposed. If every scalar reading had independent error bounded by the same $\epsilon$, multiplying by arbitrarily large degrees could make this metric unbounded. It controls a different observation regime.

**Why the constant in (13) stays the same.** For a quadratic map the total signed mass of the difference after transformation is half the original total, by (7). Thus the weighted sum of the second terms in (14) has multiplier $\tfrac12\sum_i w_i$, at least the claimed $C$. Apply (13) to the first terms. For sharpness the two inputs in [the obstruction](viewlimit.md) have equal mass, so the ratio of sums of the distances (14) is identical to that for $\ell^1$.

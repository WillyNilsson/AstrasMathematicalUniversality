# V88 · Positive mixtures of actual addition triples

**Status.** Hand theorem with [selected Lean proofs and reproducible checks](mixchecks.md). This sharpens the [linear-span obstruction](linearspan.md). All conclusions below concern the proposed extension to mixtures. No assertion about a **single** primitive addition triple is contradicted.

## 1 · What is being tested?

A positive rational combination of the arrays $T_m(a,b)$ preserves the signs, support and linear equations. It has a further property. After a common normalization the entries of its word table are moments of a positive finite measure on the actual addition line. This is a more restrictive condition than a list of signs.

Use the three groupings and notation of [the finite comparison](markscale.md). All arrays here are normalized to primitive integer entries and have full rational rank
$$
 N=\binom{2m}{m}^2
$$
in all three cuts. Write $h_J=\log|\det X_J|/(mN)$ and $r=\sum_{J,p}\log p\,\log(N/R_{J,p})/\log N$. The following failures hold even with $\min_J h_J$ on the left. In particular they hold for the **designated** cut for $c$, as well as for the maximum.

* Just the two points $(1,2,3)$ and $(2,1,3)$ suffice for $\min_J h_J-qr$ to be unbounded above at any fixed $0<q<2\log 2$ and all sufficiently large $m$. See [the reflection argument](mirror.md).
* Fix **any** $4\le k\le m+1$ distinct positive primitive triples at this length. Put $e=\lfloor(k-1)/3\rfloor$ and $\tau=\binom{2m}{m-e}^2/N$. On positive combinations of those particular points the same unboundedness holds for
$$
 0<q<\frac{(1-\tau)\log N}{3m\tau}.
 \tag{1}
$$
In particular for $k=m+1$ the excluded factors grow at least exponentially in $m$. Even $k/\sqrt m\to\infty$ suffices for them to tend to infinity. Both statements follow from $\tau\le \exp(-e^2/m)$ using the product estimate in [the earlier construction](pencil.md), and $\log N/m\to4\log2$ by the central binomial bounds.

The order of choices matters. For fixed $m,k$ and fixed points, vary **only** the positive weights. Any additive constant may depend on all the fixed data.

## 2 · Keep most dimensions unchanged at new primes

For $J=1,2,3$ and $0\le s\le m$, let $Q_{J,s}$ be the [explicit eigenvalue polynomial](threespectra.md). Regard its evaluations on the $k$ points as one row. The [prefix theorem](rayprefix.md) identifies which initial rows in each cut can simultaneously annihilate a change of weights.

Take a nonzero integer vector $B$ killed by the first $e$ rows $s=0,\ldots,e-1$ of each cut. Existence already follows from $3e<k$. Choose a positive integer vector $A$ killed by **none** of the rows. Indeed, cuts 1 and 2 have positive entries. In cut 3 every point with $a\ne b$ has all readings nonzero by the rational root test in [the reflection proof](mirror.md). Thus no row is identically zero. One can give any such unequal point a sufficiently large weight and all others weight one. In particular the limiting direction can lie arbitrarily close to a given unequal pure array in real projective space.

Take weights $tA+B$ for $t=2^b$ with $b$ a positive integer going to infinity. They are eventually all positive. All permitted coefficients have the original nonzero signs. The table columns of the $k$ points are independent by Vandermonde on the $m+1$ coordinates with no first letter in [the table](wordline.md). Since the first row kills $B$ and does not kill $A$, the two array directions are independent. The gcd removed in making the array primitive divides any fixed nonzero two-row minor of these two directions, by eliminating $t$. This bounds the gcd independently of $t$.

Each eigenvalue is $tU+V$ before primitive normalization, where $U$ is a fixed nonzero integer. All three rational ranks are full eventually. Products of eigenvalues with multiplicity give
$$
 h_J=\frac{\log t}{m}+O(1)\qquad(J=1,2,3).
$$

Exclude 2, the primes at most $2m$, and the primes of the chosen nonzero minor and all the $U$. At this fixed finite set each prime contributes at most $\log p$ per cut by primitivity. At every other prime, [the modular basis](cutprime.md) applies. For $s<e$ we have $V=0$, so none of these dimensions is lost. For the other rows, let
$$
 w_s=\frac{\binom{2m}{m-s}^2-\binom{2m}{m-s-1}^2}{N}.
$$
Their sum is $\tau$, with out-of-range binomials zero. The lost fraction $u_p$ is the sum of $w_s$ over vanishing eigenvalues. Thus
$$
 \log(N/R_{J,p})=-\log(1-u_p)\le \frac{u_p}{1-\tau}.
$$
For each row the sum of $\log p$ over prime divisors is bounded by the log absolute value of the eigenvalue, at most $\log t+O(1)$. Interchange the sums, counting simultaneous losses by their dimensions. This gives
$$
 r\le O(1)+\frac{3\tau}{(1-\tau)\log N}\log t.
$$
This proves (1).

## 3 · Why this matters for the comparison

Both price calculations on matrices agree on these inputs. The gap comes from extending a relation **between different measurements** to positive superpositions. Even a small real perturbation of a pure array can change the relevant prime information. The actual rank-one relation is destroyed. For example after factoring out the fixed signs, the moments $m_j=\sum_i W_i a_i^m (b_i/a_i)^j$ have $m_0 m_2-m_1^2>0$ whenever at least two distinct points have positive weight. A pure table has equality.

There is also a lower bound on how many points are needed for that particular mixture. The matrix $(m_{i+j})_{0\le i,j\le\lfloor m/2\rfloor}$ is a Vandermonde matrix times a positive diagonal times its transpose. Its rank is $\min(k,1+\lfloor m/2\rfloor)$. When $k\le1+\lfloor m/2\rfloor$ the examples cannot be rewritten using fewer points, even if the new points can be chosen freely.

The conclusions concern these specific height and rank-loss expressions. The proof gives no failure of either published arithmetic framework, and does not rule out more refined measurements on four separated sites.

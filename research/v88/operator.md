# V88 · A simultaneous bound by weighted multilinear norms

**Status.** Hand proof for review. We use only the direct AAC comparison in [arithmetic.md §§1–5](arithmetic.md), the [symmetric-copy lemma][gain] and elementary estimates on arrays. In particular this proof does not use either OpenAI height theorem. It works for all tensors. The numerical bound can be larger or smaller than the Frobenius bound. For a minimal starting witness the separate [squared mass argument](square.md) and [its consequences](combined.md) give a charge bounded by both.

## 1 · Statement

Use the notation of [arithmetic.md](arithmetic.md), with a fixed global $H$ and scale $\lambda>0$. Group all indices at each distinct site into one index. Let $T=(T_a)$ be a nonzero integral tensor at distinct sites $x_1,\dots,x_m$ with finite alphabets $A_i$. A scalar can be represented at a single site. For a probability vector $\theta=(\theta_i)_{i=1}^m$ and an archimedean place $w$, define

$$
M_{w,\theta}(T)=
\max_{p_i\ \mathrm{probability\ on}\ A_i}
 \sum_{a\in\prod_i A_i}|T_a|_w \prod_i p_i(a_i)^{\theta_i}.
\tag{1}
$$

A factor with exponent zero is always one, even for zero probability. This is the norm of the **entrywise absolute** multilinear form on the product of the $\ell^{1/\theta_i}$ unit balls, using $\ell^\infty$ at exponent zero. In fact nonnegative inputs suffice, and at positive exponents $p_i^{\theta_i}$ range over the positive-orthant unit sphere.

There is one simultaneous family of local laws $\pi_v$ as in [arithmetic.md (9)](arithmetic.md) and one compact convex set $D$ of normalized mean width one containing $0$, possibly a segment. For each placement let $E_i$ be the arc of directions exposing $x_i$ in $\operatorname{conv}\{x_j\}$, with ties ignored. Each nonvertex has arc measure zero. For one site take the full circle. For every $e\in D$ put

$$
\theta_i(D,e)=\frac12\int_{E_i} h_{D-e}(g)\,d\vartheta,\qquad
g=(\cos\vartheta,\sin\vartheta).
\tag{2}
$$

These weights are nonnegative and total one. Simultaneously for all $T$, placements and $e\in D$ we have

$$
\boxed{\quad
\sum_{v\nmid\infty} n_v \left(H(T)-\int P(T)\,d\pi_v(P)\right)
\le \lambda\sum_{w\mid\infty} n_w\log M_{w,\theta(D,e)}(T).
\quad}
\tag{3}
$$

Thus one may minimize the right side over $e$ separately for each test. The spread set is common to the tests. This quantifier order matters in applications. Replacing the expectations by $B_v(T)$ preserves the inequality. The same extension to denominators, increasing number fields and all scales as in [arithmetic.md §§6–7](arithmetic.md) applies, with the same $D$ for all scales.

## 2 · Two elementary properties of the norms

For two arrays on the same sites the product identity
$$
M_{w,\theta}(U\otimes V)=M_{w,\theta}(U)M_{w,\theta}(V)
\tag{4}
$$
holds even though a probability law on a product alphabet may couple its two coordinates. Indeed at each site write this law as $p_i(a_i)q_i(b_i\mid a_i)$, assigning an arbitrary conditional law when the marginal is zero. For each fixed tuple $a$, the inner sum over $b$ using these conditional laws is at most $M_{w,\theta}(V)$. Bound the remaining sum by $M_{w,\theta}(U)$. Independent maximizing distributions give equality.

For a nonzero rectangular subarray $C$ of $T^{\otimes k}$ on subsets of cardinalities $R_i$ in the respective word alphabets, take uniform distributions on those subsets in (1). Equations (1) and (4) imply
$$
\log\|C\|_{1,w}
 \le k\log M_{w,\theta}(T)+\sum_i\theta_i\log R_i.
\tag{5}
$$
At a zero exponent the test can count additional entries outside the subarray. Their contributions are nonnegative, so the inequality still holds. The maximum in (1) depends continuously on $\theta$, including the boundary of the simplex. For the upper limit take a converging subsequence of optimizing laws. Each disappearing exponent has limsup factor at most one. For the lower limit approximate any optimizing laws at the limiting weights by strictly positive laws and then vary the exponents. A nonzero entry gives a positive lower bound independent of $\theta$.

## 3 · Charging every angular interval

First fix a nonempty finite set $J$ of finite places. Let $s=\sum_{v\in J}n_v$, $\rho=\lambda/s$, and take the common spread $Z$ from [arithmetic.md (3)](arithmetic.md) translated to contain $0$. Put $D=\rho^{-1}\operatorname{conv}Z$. Suppose a nonzero array $C$ admits a finite group of symmetries preserving the sample weights and partitions, acting transitively on the $R_i$ symbols at each site. For all $e\in D$ we claim
$$
H(C^Z)-H(C)\ \ge\ \rho\sum_i\theta_i(D,e)\log R_i.
\tag{6}
$$

First take $\rho e\in Z$ and use the translated spread $Z'=Z-\rho e$, which contains zero and has the same spread price. Order the sites in **decreasing** order of $R_i$. At each step tell the index at $x_i$ to $x_i+Z'$. Use the previous compact union of sets, starting with the original finite point set, as the containing set for the [AAC symmetric-copy lemma][gain]. The partitions after each step remain invariant under the group, the original point still knows its symbol, and the previous union contains the support. Thus each increase in $H$ is at least the increase in mean width times $\log R_i$.

Resolve the successive width changes into integrals of support increments. These are pointwise nonnegative. At any direction $g\in E_j$, the full support increase is $h_{Z'}(g)$, by the Minkowski sum identity for the final convex hull. By the time site $j$ has been copied, this full increase has already occurred, since the support of $x_j+Z'$ there is the final one. Each contribution up to that step is charged at least $\log R_j$. Integrate over the arcs and use $h_{Z'}=\rho h_{D-e}$. This proves (6). The right side of (6) is affine in $e$, so it also holds for every $e$ in the convex hull of $\rho^{-1}Z$. No actual translated copy containing the original sites is needed for an interior $e$ outside $\rho^{-1}Z$.

## 4 · Arbitrary tensors and a common selection

In $T^{\otimes k}$ group the words at each site by their own letter counts. The resulting collection of rectangular blocks has polynomial size in $k$. Their zero-padded sum recovers the power. The [ordinary-sum bound][sum] gives one nonzero block $C$ with
$$
H(C)\ge kH(T)-O_{T,x}(\log(k+1)).
$$
Coordinate projection gives $P(C)\le kP(T)$ simultaneously for all local prices. Simultaneous permutations of the $k$ copies preserve the block, its coefficients and all its partitions. They act transitively on each individual alphabet of words with the prescribed counts. There is no assumption of transitivity on the joint alphabet. Thus (6) applies to $C$.

Insert this $C$ in [arithmetic.md (3)](arithmetic.md). Combining (5) at all archimedean places and (6) cancels the type cardinalities exactly because $s\rho=\lambda$ and $\sum_{w\mid\infty}n_w=1$. The lower bound on $H(C)$ and upper bound on the local prices give
$$
k\sum_{v\in J}n_v(H(T)-B_v(T))
\le k\lambda\sum_{w\mid\infty}n_w\log M_{w,\theta(D,e)}(T)+s\,O_{T,x}(\log(k+1)).
$$
Divide by $k$ and let $k$ grow at fixed $J$.

For simultaneous selection, apply this argument to the **product of separately chosen blocks** for powers $k m_j$ of a finite list of tests with nonnegative integer multiplicities $m_j$. Ignore zero multiplicities. In particular each factor uses its own sites, arcs, weights and allowed $e_j\in D$. The same spread $Z$ works before taking the product, and the product spread price is additive as in [arithmetic.md §5](arithmetic.md). This permits the use of (6) separately on each factor, even when factors have overlapping sites. The finitely many logarithmic errors vanish after division by $k$. The resulting inequality has left side
$$
\sum_{v\in J}n_v\inf_P\sum_j m_j\big(H(T_j)-P(T_j)\big)
$$
and right side the corresponding sum of charges from (3). The separation argument of [arithmetic.md §5](arithmetic.md) now gives laws for this fixed $J$ and $D$ satisfying all constraints simultaneously.

Take $J$ increasing to all finite places, retaining $D$ alongside the laws, by compactness as in the directional refinement of that section. At a limit $D$ every $e\in D$ is a limit of points $e_J\in D_J$ in the approximating sets. Supports converge uniformly, so (2) and the continuity proved after (5) pass the bound to the limit for any fixed finite sub-sum of losses. Increase the finite sub-sum using nonnegativity. This proves (3). The same compactness argument for $D$ works when passing up the tower, since the archimedean charges are unchanged under extension. Scaling all locations by a common positive number preserves the arcs $E_i$.

## 5 · Checks and limitations

* **One site.** The norm in (1) is the largest entry modulus. This agrees with the scalar valuation bounds.
* **Two sites.** Some $e\in D$ gives both weights $1/2$. Indeed each semicircle weight can be made at least $1/2$ by [arithmetic.md (7)](arithmetic.md), and the two affine weights sum to one on the convex set $D$. Thus (3) gives the ordinary Euclidean operator norm of the matrix of absolute values as an admissible charge, at most its Frobenius norm. This matrix statement has separate proofs using minors.
* **Six pairs.** At the origin write the weight $\theta_0$. Hölder on the six pairs bounds the sum (1) by $1^{\theta_0}2^{\theta_1}2^{\theta_2}=2^{1-\theta_0}$, since each terminal symbol occurs twice. Uniform distributions give equality. Maximizing $\theta_0$ therefore recovers the directional cap bound in [arithmetic.md §5](arithmetic.md), now as an instance of a bound on arbitrary arrays.
* **A dense rank-one array.** On an all-ones $2\times2\times2\times2$ array, (1) gives $2^3$ for every $\theta$, whereas the Frobenius norm is $2^2$. The new charge alone need not imply the full Frobenius comparison. On this particular rank-one example the true losses vanish by scalar extraction and integral preparation.

## 6 · Separate archimedean choices and price-preserving restrictions

Two useful strengthenings follow with the same laws.

First, the center $e$ in (2) may be chosen separately at each infinite place. With $e_w\in D$ use $\bar e=\sum_{w\mid\infty} n_w e_w$ for the gain in (6) and use $e_w$ at $w$ in (5). Since the weights are affine in $e$, the type cardinalities still cancel. The compactness and separation proof applies to these choices as well. Write
$$
C_D(T)=\sum_{w\mid\infty}n_w\min_{e\in D}\log M_{w,\theta(D,e)}(T).
$$
The minimum exists by continuity. The bound (3) therefore holds with $\lambda C_D(T)$, and for arbitrary nonzero $K$-arrays by clearing denominators and applying the product formula. In the latter case the finite sum of losses may have finitely many negative terms.

Second, suppose $T$ is integral and form a nonzero array
$$
Y_k=\sum_{a=1}^{r_k}\left(\bigotimes_i L_{a,i,k}\right)T^{\otimes k}
$$
using matrices over $K$ at the same sites. Fix the site set throughout, allowing changes of dimensions. At a finite place set $b_{v,k}=\max_a\prod_i\max_{s,t}|(L_{a,i,k})_{st}|_v$. Suppose $\log r_k=o(k)$ and $kH(T)-H(Y_k)=o(k)$ along an unbounded sequence of $k$. Then
$$
\sum_{v\nmid\infty}n_v\left(H(T)-\mathbb E P(T)\right)
\le \lambda\liminf_k\frac1k
\left(C_D(Y_k)+\sum_{v\nmid\infty}n_v\log b_{v,k}\right).
\tag{7}
$$
The liminf uses that same sequence. In particular (7) permits changing bases, projecting to an informative block or dropping redundant entries wherever the geometric price is asymptotically retained.

To prove this fix a finite set $J$ of finite places. For any local price $P$ at $v\in J$, divide each nonzero matrix by a largest entry to obtain an integral map there. The ordinary-sum bound at width $W$ of the site set gives
$$
k(H(T)-P(T))\le H(Y_k)-P(Y_k)+\lambda\log b_{v,k}
       + kH(T)-H(Y_k)+ W\log r_k .
$$
For $v\notin J$ the quantity $H(Y_k)-P(Y_k)+\lambda\log b_{v,k}$ is nonnegative by (1) of [arithmetic.md](arithmetic.md), since $F_v(Y_k)\le b_{v,k} F_v(T)^k\le b_{v,k}$. Therefore when summing the displayed estimate over $J$ we may enlarge **only the first three terms** on the right to all places. The last terms cost $o(k)$ at this fixed $J$. Taking expectations and applying the bound with $C_D$ to $Y_k$ gives (7) on division, passage to the limit and then enlargement of $J$. This order also allows the denominators of the maps to change with $k$.

For example, the all-ones array of §5 projects integrally to the scalar one retaining its price. Formula (7) gives zero in this case. Whether the right side of (7) can always be made at most the general Frobenius charge is left open for this particular optimization over restrictions. The squared mass argument does not require this optimization.


[gain]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L191-L240
[sum]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L284-L299

# V88 · An adelic comparison from the AAC witness

**Status.** Hand proof using the original AAC mass. For a minimal starting witness see also [the squared mass argument](square.md) and [the resulting stronger estimates](combined.md). This note uses the [calibration and matrix lemma](rigidity.md) and the original AAC theorems on [spreading][spread] and [local functionals][local]. This comparison uses the *same* global AAC witness throughout. The first unrestricted estimate uses an archimedean $\ell^1$ norm. A [weighted multilinear estimate](operator.md) sharpens it on all formats with the same simultaneous selection. We obtain the Frobenius estimate for matrices, and for some larger classes we get a stronger bound on the same finite-place losses. For a prescribed minimal global witness, [blocks.md §5](blocks.md) obtains the general Frobenius comparison of [ERH Theorem 4.2][erh] using the OpenAI argument as a separate input.

## 1 · A global choice and its local tests

Fix a number field $K$, write $O=\mathcal O_K$ and use a homogeneous [AAC witness obeying Liouville][exists]. Denote the calibrated geometric price over $K$ from [rigidity.md](rigidity.md) by $H$. Use natural logarithms, $|p|_v=p^{-1}$ at $v\mid p$ and the ordinary modulus at infinity. The local degrees $n_v=[K_v:\mathbb Q_w]/[K:\mathbb Q]$ are relative to the place $w$ below $v$. Thus $\sum_{v\mid\infty}n_v=1$. At a finite place put $F_v(T)=\max_i|T_i|_v$. For $q=1,2$ define

$$
h_{q,\infty}(T)=\sum_{v\mid\infty}n_v\log\|T\|_{q,v}
$$

using the ordinary array norms. Fix $\lambda>0$.

At each finite place $v$, [finite.md §1](finite.md) converts the AAC local functionals $G$ at $|\cdot|_v^\lambda$ to precisely the prices $P$ of [ERH §4.2][rules] at $(v,\lambda)$ satisfying
$$
P(T)\le H(T)+\lambda\log F_v(T).
\tag{1}
$$
This includes the scalar convention, the direct-sum law, the common width and scalar clearing from $O$ to $K$.

## 2 · The quantitative comparison

Write $B_v(T)$ for the supremum of $P(T)$ over the AAC local functionals just described. By [finite.md](finite.md), these are exactly the admissible prices of [ERH (4.3)][erh]. The upper estimates below need only §1, since enlarging the supremum can only decrease $H-B_v$.

**Theorem.** For every finite nonempty set $J$ of finite places and nonzero integral $T$,

$$
0\le \sum_{v\in J}n_v(H(T)-B_v(T))\le\lambda h_{1,\infty}(T).
\tag{2}
$$

There is a refinement using copies. Write $s=\sum_{v\in J}n_v$ and $\rho=\lambda/s$. One nonempty compact set $Z$ of Euclidean width $\rho$, independent of $T$, works for the whole family of estimates

$$
\sum_{v\in J}n_v(H(T)-B_v(T))
\le\lambda h_{1,\infty}(T)-s\big(H(T^Z)-H(T)\big).
\tag{3}
$$

Here $T^Z$ remembers the same coefficient for each basis tuple and copies the corresponding basis index at each slot $x$ to $x+Z$. Its price is the supremum of the log values on finite lists of these copies. It is the AAC layout log size. Any common translate of $Z$ gives the same price by translation invariance. We may assume $0\in Z$. Then $H(T^Z)\ge H(T)$ by forgetting the extra copies. The width identity for compact sets follows by taking finite subsets in [`ghzRateOn`][ghz] and approximating the compact set by finite nets, using the support-function formula for mean width.

**Proof.** Use the [weighted valued points][weights] with weights $n_v/s$, valuations $|\cdot|_v^\lambda$ and mass coefficient $\rho$. For a nonzero algebraic integer $a$ the ordinary product formula gives

$$
\sum_{v\in J}\frac{n_v}{s}\lambda\log |a|_v
+\rho\log\max_{w\mid\infty}|a|_w\ \ge 0,
$$

since omitted finite terms are nonpositive and a maximum bounds the archimedean average. This verifies the defining scalar hypothesis. With a singleton $J$, [`exists_nonempty_localFunctional`][nonempty] proves existence at each place, so the suprema above are finite for nonzero tensors by (1).

Apply [`exists_spreadSizeLE`][spread], then [`size_spread_le`][local] on the full finite array layout with the chosen set of sites. The latter uses strict upper bounds $y_v$ on the local log sizes. On a finite layout the [supremum defining the size][layout] equals the value at its full support by `apply_tensorOn_mono`. Thus $y_v=B_v(T)+\epsilon$ works. Taking $\epsilon\downarrow0$ and multiplying by $s$ gives

$$
sH(T^Z)\le \sum_{v\in J}n_v B_v(T)+\lambda\log\left(\sum_i\max_{w\mid\infty}|T_i|_w\right).
\tag{4}
$$

In these applications $Z$ is the inverse image under the calibration map of the compact AAC spread set. Its construction precedes the choice of tensor. Subtracting $sH(T)$ from both sides of (4) identifies the needed gain.

To sharpen the house term, take powers and balance the archimedean places by units. Put $a_w=\log\|T\|_{1,w}$ and $\bar a=\sum_{w\mid\infty}n_w a_w$. By Dirichlet's unit theorem the vectors $(\log|u|_w)_{w\mid\infty}$ for $u\in O^\times$ form a full lattice in the hyperplane of weighted mean zero. Choose $u_k$ with

$$
\log|u_k|_w=k(\bar a-a_w)+O_K(1)
$$

by rounding in a fundamental domain. The house mass of $u_k T^{\otimes k}$ is bounded by

$$
\sum_{w\mid\infty}|u_k|_w\|T\|_{1,w}^k
\le \#\{w\mid\infty\}\exp(k\bar a+O_K(1)).
$$

This multiplication by a unit is invisible to every finite local witness and to $H$. Consequently $B_v(u_kT^{\otimes k})=kB_v(T)$. The spread price is $kH(T^Z)$ because each finite truncation uses the identical slots for each factor and the logarithmic value is additive there. Apply (4), divide by $k$ and let $k$ tend to infinity. This gives (3) and hence (2).

The sum over all finite places converges for integral $T$ by monotonicity and (2). For $K$-tensors clear denominators and use the scalar rule and product formula. Equivalently,

$$
0\le\sum_{v\nmid\infty}n_v\big(H(T)+\lambda\log F_v(T)-B_v(T)\big)
\le\lambda\left(h_{1,\infty}(T)+\sum_{v\nmid\infty}n_v\log F_v(T)\right).
\tag{5}
$$


## 3 · A gain from an exposed vertex

Let $U$ be the set of occupied sites with at least two distinct points. Suppose a finite symmetry group of the sample presentation preserves every partition and coefficient and acts transitively on the $r_j$ possible basis indices at site $x_j$. It suffices to assume transitivity at the vertices of $\operatorname{conv}U$. Put $r=\min_j r_j$ over those vertices. Choose a vertex $a$ with $R$ possible indices, and let $\alpha\in(0,\pi]$ be the angle of its cone of outward unit normals. For the endpoint of a segment take $\alpha=\pi$. Then

$$
H(T^Z)-H(T)\ \ge\ \rho\left(\log r+c_\alpha\log(R/r)\right),
\qquad c_\alpha=\frac{1-\cos(\alpha/2)}{2}.
\tag{6}
$$

To prove this, choose a translate $Z'$ of $Z$ containing the origin. Copy the index at $a$ to $a+Z'$ first, then the indices at the other vertices to their translates one at a time. At each step the earlier support is contained in the union $B$ of $U$ with the previously added sets. All partitions still have the same symmetries, and the original point knows its index. The AAC [symmetric-copy lower bound][gain] gives a gain of at least $\log r_j$ times the increase in $W(B)$. This applies to compact sets directly. The final hull is $\operatorname{conv} U+\operatorname{conv} Z'$, so these nonnegative width increases sum to $\rho$. The unneeded copies at interior sites can only increase the value. It remains to lower-bound the first increase by $c_\alpha\rho$ for a suitable translate.

Let $E$ be the normal arc at $a$, with midpoint direction $d$, and $b=\alpha/2$. Choose $e\in Z$ minimizing $d\cdot e$ and take $Z'=Z-e$. In directions $g\in E$ the previous support value was $a\cdot g$, so the increase is at least

$$
\frac12\int_E h_{Z-e}(g)\,d\theta
=\frac12\left(\int_E h_Z(g)\,d\theta+2\sin b\,h_Z(-d)\right).
\tag{7}
$$

Here is a short support-function proof of the required comparison. Let $L$ be the circular segment $\{z:\|z\|_2\le1,\ d\cdot z\ge\cos b\}$. In angle coordinates its support $l$ satisfies
$l+l''=\mathbf 1_E\,d\theta+2\sin b\,\delta_{-d}$ in the distributional sense. Indeed it is $1$ on $E$ and a fixed endpoint dotted with the unit direction on each of the two remaining arcs. The derivative matches at the endpoints of $E$ and its jump at $-d$ is the chord length $2\sin b$. For a polygon with support function $h$, $h+h''$ is a nonnegative measure by the same calculation, with an atom equal to each edge length at its outward normal. These formulas include segments by approximation. Integrating by parts on the circle yields

$$
\int_E h\,d\theta+2\sin b\,h(-d)=\int l\,d(h+h'').
$$

The body $L$ contains a disk of radius $c_\alpha$ centered at $(1+\cos b)d/2$. Its support function is $c_\alpha$ plus a linear term which integrates to zero against $h+h''$. Thus the last integral is at least $c_\alpha\int h\,d\theta$. Approximate $\operatorname{conv}Z$ by polygons with uniformly convergent supports. Equation (7) is at least $c_\alpha W(Z)$ as claimed. This proves (6).

**Six pairs.** At the origin put the pair $(i,j)$, $0\le i,j<3$, $i\ne j$, and at $(1,0),(0,1)$ put $i,j$ separately. All six coefficients are one. Simultaneous permutations of the three letters preserve the support and act transitively on each of the three indices. We have $r=3$, $R=6$ and $\alpha=\pi/2$ at the origin. Combining (3) and (6) gives, even after increasing $J$ to all finite places,

$$
\boxed{\quad
\sum_{v\nmid\infty} n_v(H(T)-B_v(T))
\le\lambda\,\frac{1+1/\sqrt 2}{2}\log 2 .
\quad}
\tag{8}
$$

The constant is about $0.59164$, compared with $\tfrac12\log6\approx0.89588$ from a generic Frobenius estimate. The left side concerns the original array with no extra copies. The spread occurs only in the proof. The estimate restricts the total loss for this witness family. It does not evaluate $H(T)$ or prove equality of all prices of the six pairs. For $m$ unit coefficients and $r\ge\sqrt m$, the weaker term $\rho\log r$ of (6) already gives the Frobenius bound. These comparisons concern the form of the estimates. Independent witness choices in different theorems need not define the same $H$.

## 4 · Frobenius bound for all two-site tensors

For a nonzero matrix $T$ at any two distinct sites, the estimate (2) holds with $h_{2,\infty}$ in place of $h_{1,\infty}$. The case of coincident sites follows directly from the scalar product formula applied to any nonzero entry and the one-site valuation formula. We give the proof for integral $T$ and finite $J$.

In $T^{\otimes k}$ group row words by their row letter counts, and column words by their column letter counts. The number of pairs of types is polynomial in $k$. These form rectangular submatrices $A$ which, after padding, sum to the full power. By [the sum estimate][sum] one nonzero block satisfies

$$
H(A)\ge kH(T)-O_T(\log(k+1)).
$$

Projection is integral, so $B_v(A)\le kB_v(T)$ for *every* finite place. Coordinate permutations of the $k$ factors are simultaneous symmetries of this block. They act transitively on its $R$ rows and on its $C$ columns, even though the nonzero entries can have different coefficients. In (6) choose the endpoint with the larger index set. Since $c_\pi=1/2$, its conclusion is

$$
H(A^Z)-H(A)\ge \frac{\rho}{2}\log(RC).
$$

On the other hand Cauchy–Schwarz at each infinite place gives

$$
h_{1,\infty}(A)\le h_{2,\infty}(A)+\tfrac12\log(RC)
\le k h_{2,\infty}(T)+\tfrac12\log(RC).
$$

Insert both in (3) for $A$. The cardinality charges cancel since $s\rho=\lambda$. Using the upper bounds on all $B_v(A)$ and the lower bound on $H(A)$ gives

$$
k\sum_{v\in J}n_v(H(T)-B_v(T))
\le k\lambda h_{2,\infty}(T)+s\,O_T(\log(k+1)).
$$

Here $J$ is fixed while $k$ grows. Divide by $k$, take the limit, then enlarge $J$. Clearing denominators yields the corresponding projective statement (5). The method extends to any class with type blocks for which the gain pays at least half the logarithm of the number of nonzero entries. Transitivity alone gives only (6) in general.


## 5 · One distribution for all tensors

The supremum comparison can also be made simultaneous in the sense of an average. For a fixed $K,H,\lambda$ there are probability measures $\pi_v$ on admissible prices at each finite place such that, for every nonzero integral tensor $T$,

$$
\sum_{v\nmid\infty} n_v\left(H(T)-\int P(T)\,d\pi_v(P)\right)
\le \lambda\,C(T).
\tag{9}
$$

The allowed charges $C(T)$ include $h_{1,\infty}(T)$ for all tensors, $h_{2,\infty}(T)$ for two-site matrices, and $h_{1,\infty}(T)-\log r-c_\alpha\log(R/r)$ whenever (6) applies. Different charges for the same tensor may all be imposed. We can work in the pointwise closure of the AAC local prices. Every such limit still satisfies the ERH finite-place rules and (1), and hence has an AAC lift by [finite.md](finite.md).

Here are the compactness details. At a fixed finite place every nonzero $T$ has $P(T)$ between $\lambda\log F_v(T)$ and $H(T)+\lambda\log F_v(T)$ by projection and (1). Thus the closure just specified is compact in the product of those intervals. All geometric price rules for fixed tensors and placements are closed, treating the zero tensor separately. Radon probability measures on this compact Hausdorff space form a compact convex space in the weak-star topology. Evaluating a fixed tensor and integrating is continuous there.

First keep a finite $J$ and finitely many tests $T_j$ and charges. For any nonnegative integer multiplicities $m_j$ use their tensor product, with $k m_j$ copies of each. In a matrix test charged at $h_{2,\infty}$ substitute the single type block of §4 for its entire power, ignoring zero multiplicities. Apply (3) to the resulting product. Its spread log price is the sum of the spread log prices. Indeed on a finite set of points the product partitions group the marks of every factor there. Taking the supremum preserves addition, since one finite union can approximate the finitely many suprema simultaneously. The same compact $Z$ is used for every factor. Translating $Z$ separately in evaluating each of those summands does not change it. Thus the gains of (6) and §4 apply to each relevant factor. The archimedean log $\ell^1$ charge adds under products. For the local supremum of the product, the same $P$ at a given place evaluates every factor, and each selected matrix block has price at most $k m_j P(T_j)$ there. The lower bound on $H$ loses only $O(\log(k+1))$ for each selected matrix block. Dividing by $k$ and passing to the limit gives

$$
\sum_{v\in J}n_v\inf_{P}\sum_j m_j\big(H(T_j)-P(T_j)\big)
\le \lambda\sum_j m_j C(T_j).
$$

This extends by scaling and continuity to all nonnegative real weights. If the compact convex set of achievable vectors of expected summed losses for the finite list missed the coordinatewise lower orthant with corner $(\lambda C(T_j))_j$, strict separation would give nonnegative weights violating that inequality. Thus the required laws exist for the finite list and $J$. Taking the union of finitely many place sets only strengthens all their requirements because the losses are nonnegative for integral inputs. Product compactness over the finite places now gives (9) simultaneously, by the finite intersection property and monotone limits of the sums. The same argument as for (5) covers denominators.

### A directional refinement for the same law

Keep the precise directional contribution (7) before inserting the uniform estimate $c_\alpha$. There exists one compact convex body $K_*$ of mean width one containing $0$, possibly a segment, such that in addition to the stated tests (9) holds simultaneously with $c_\alpha$ replaced by
$$
c(K_*,E)=\frac12\left(\int_E h_{K_*}(g)\,d\theta+
                    2\sin(\alpha/2)\,h_{K_*}(-d)\right).
$$
Here $E$ and $d$ are the normal arc and its midpoint for the requested vertex in each test. This coefficient is independent of translating $K_*$. It is at least $c_\alpha$ by §3.

For finite $J$ take $K_*=\rho^{-1}\operatorname{conv}(Z)$ after translation to contain $0$. The entire preceding separation proof works with this common $K_*$ since (7) holds in every orientation. To pass to all places, keep the body as a variable alongside the probability laws. The class of compact convex sets containing zero with mean width one is compact in Hausdorff distance by the diameter bound and the Blaschke selection theorem. The directional coefficient is continuous in the support function. All finite subfamilies of the constraints admit a common choice by taking the union of their finite place sets and using nonnegativity of omitted losses. Compactness gives a single body and laws for all tests. Keeping the body in the subsequence argument of §7 at scale one gives the same conclusion on the tower, and positive dilations do not change the normal arcs.

Averaging $c(K_*,E)$ over rotations of a given normal arc yields
$$
\frac{\alpha+2\sin(\alpha/2)}{2\pi},
$$
since the average of $h_{K_*}$ on the unit circle is $W(K_*)/\pi=1/\pi$. For the six pairs the loss bound averaged over orientations is therefore
$$
\lambda\left(1-\frac{\pi/2+\sqrt 2}{2\pi}\right)\log 2
\ \approx\ 0.3638474564\,\lambda .
$$
Each finite partial sum is continuous in the rotation and the losses are nonnegative, so the averaged inequality passes to the full sum. Some fixed orientation has $c(K_*,E)$ at least its mean. Thus the same improved bound holds in that orientation at every scale with the laws obtained from scale one by dilation. This is a choice of calibrated coordinate orientation. No rotation invariance of $H$ or of local prices has been assumed.


## 6 · Finite number fields and a prescribed starting witness

The previous sections apply to every fixed homogeneous AAC witness that obeys Liouville. For a prescribed **minimal** starting witness, extensions with all the same properties exist on every larger number field. [The proof and Lean references](ground.md) cover both the relation
$$
p\preccurlyeq B\text{ over }O_K
\quad\Longleftrightarrow\quad
\iota p\preccurlyeq \iota B\text{ over }O_L
\tag{10}
$$
and extension retaining the given values and minimality.

## 7 · All number fields and all scales

Choose an increasing tower starting at the given number field and exhausting $\overline{\mathbb Q}$. Apply §6 successively with minimal witnesses. After one fixed coordinate calibration their natural log prices agree on every overlap, including nonintegral tensors by denominator clearing. Their union $H$ is a geometric tensor functional on $\overline{\mathbb Q}$ since each rule concerns only finitely many coefficients. In particular every tensor price over the specified starting field is preserved.

We give the passage for the local laws, following [OpenAI's simultaneous comparison, §2.1, pp. 10–11][simult]. Use (9) at scale one at each level. For a rational prime $p$, first choose a place $v\mid p$ of that level with probability $n_v$, then choose the local price according to its law. These probabilities sum to one since $\sum_{v\mid p}[K_v:\mathbb Q_p]=[K:\mathbb Q]$. On restriction to a lower number field the probability of a place $w$ is $\sum_{v\mid w}n_v=n_w$, and the normalization $|p|_v=p^{-1}$ is unchanged.

At every level use the compact space of pairs consisting of a place above $p$ and a local price at scale one satisfying the ERH rules and (1) with the fixed $H$. There are finitely many places and the intervals from §5 bound the prices. The space is metrizable since the evaluations on tensors with rational placement coordinates separate prices by the wire movement bound, and there are countably many such evaluations. Restriction between levels is continuous. Regard each level's law as a law on the product of these spaces over all levels, using its restrictions below the current level and arbitrary fixed pairs above. Take weakly convergent subsequences diagonally over all $p$, possible by compact metrizability. The limiting laws are supported on compatible families, since the compatibility constraints between any two fixed levels are closed and eventually satisfied. Each family defines a place and an ERH local functional on $\overline{\mathbb Q}$. The normalized place distributions on every number field follow by restriction from a sufficiently high level. This argument asserts the local rules and domination on the union. It does not require the auxiliary AAC rings $\Omega_v$ at different levels to have been identified.

For an integral tensor retain finitely many rational primes and pass (9) to the limit by continuity of each evaluation. The allowed charges there are unchanged by extension of the number field. Use nonnegativity termwise and increase the finite set of primes. Finally on this **same** probability space set

$$
P_\lambda(T;x)=\lambda P_1(T;x/\lambda),\qquad \lambda>0.
$$

This has scalar value $\lambda\log|c|_v$, and the direct-sum law follows by rescaling $W$ and the soft maximum together. It is continuous in the scale by the movement bound. Since $H$ is homogeneous and all the allowed charges in (9) are unchanged by positive dilation, we obtain simultaneously

$$
P_\lambda(T)\le H(T),\qquad
\sum_p\mathbb E_p\big[H(T)-P_\lambda(T)\big]\le\lambda C(T)
$$

for every nonzero integral placed tensor. The support statement holds for every tensor on the same support because the defining price spaces imposed (1) pointwise on every input. This matches the quantifier order of [OpenAI's Theorem 1.3][simultstatement], with the charges proved in §5. With the original mass the proof does not give the general $\ell^2$ charge or the archimedean local functionals of the Hodge comparison theorem. For minimal $F$, [blocks.md §5](blocks.md) explains the separate application of that upstream proof to the same global $H$. [The new mass argument](square.md) gives another route for finite places.


[simult]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=10
[simultstatement]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=3
[exists]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L128-L136
[weights]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/AdelicLogBounds.lean#L36-L68
[layout]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/Basic.lean#L128-L154
[ghz]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/GHZRate.lean#L53-L65
[gain]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L191-L240
[spread]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Spreading/Main.lean#L125-L158
[local]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/ProductFormula/LocalFunctional.lean#L185-L228
[nonempty]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/ProductFormula/LocalFunctional.lean#L230-L242
[sum]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L284-L299
[rules]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29

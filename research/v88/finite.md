# V88 · Exact matching of the admissible finite-place witnesses

**Status.** Hand proof for review. Lean checks the equivalence between tests and bounded expansions, invariance of the actual AAC relations and the lifting criterion for constant-ring functionals. See [the module guide](lean/README.md). Identifying those functionals with the prices in [ERH §4.2][erh] still uses the hand geometry and tensor arguments in [rigidity.md](rigidity.md). For §§5–6 we give a [direct proof](characters.md) based on [OpenAI's Gauss extension][gaussprop]. The residue field may be finite, and the valuation may be discrete.

## 1 · The correspondence

Fix a number field $K$, its ring of integers $O$, a finite place $v$, and $\lambda>0$. Use $|p|_v=p^{-1}$ for $v\mid p$. Fix a geodesic global AAC functional $F$ with the calibration of [rigidity.md](rigidity.md). Write $H$ for its global logarithmic price in calibrated coordinates. Homogeneity of $H$ may be assumed when using the geometric terminology of [ERH §4.2][erh]. It plays no role in the local correspondence.

The restrictions to $K$ of the AAC [local functionals][local] of $F$ at $\sigma(a)=|a|_v^\lambda$ are **exactly** the finite-place prices $P$ of [ERH §4.2 and (4.3)][erh] satisfying

$$
P(T)\le H(T)+\lambda\log\max_i |T_i|_v .
\tag{1}
$$

The map to prices takes natural logarithms on $O$-arrays, with $\log 0=-\infty$, and clears denominators using the scalar rule. Both directions are proved below. This gives equality of the two suprema over local prices. One lift of a price works on every constant tensor. We make no claim of a unique lift, and we do not identify two measures merely from equality of their admissible classes.

### From an AAC local functional $G$ to a price

Write $F_v(T)=\max_i|T_i|_v$.

First $G(c)=|c|_v^\lambda$ for $0\ne c\in O$. The upper bound is [`apply_scalar_le`][scalar]. For the reverse use a one-term hull comparison as in [rigidity.md](rigidity.md). Every image $S$ of the $k$th power of scalar one matches $c^k S$ from scalar $c$. The factor $|c|_v^{k\lambda}$ after applying any form is cancelled by the right log bound $k\lambda\log|c|_v$. Thus $(1,0)\preccurlyeq\{(c,\lambda\log |c|_v)\}$ in ordinary tensor notation. Applying [`le_mul_exp`][monotone] with multiplier $G(c)/|c|_v^\lambda$ proves the reverse bound. Projection of any nonzero integral tensor onto a nonzero entry now shows that its $G$-value is positive.

For any nonzero $K$-tensor choose $0\ne d\in O$ making $dT$ integral and set

$$
P(T)=\log G(dT)-\lambda\log|d|_v .
$$

This is well-defined by the scalar rule, gives the required scaling, and we set $P(0)=-\infty$. A matrix integral at $v$ can be cleared by a denominator in $O$ outside the corresponding prime, since the finite-place valuation ring in $K$ is the localization of $O$ there. Its denominator costs zero at $v$. Thus [the local matrix lemma](rigidity.md) gives monotonicity for all $v$-integral local maps. Products, convexity and the movement bound follow as for $H$ using the common metric. The direct-sum proof uses only selection, permutations and padding by zero, all integral, together with [the ordinary-sum bound][sum] and the common diagonal prices. A nonzero tensor on one site has price $\lambda\log F_v(T)$ by projection onto an entry of maximal absolute value and inversion by the column of entry ratios, so the one-site direct-sum rule also holds. Finally, divide $T$ by a maximal entry, clear the remaining denominators by a $v$-unit and use $G\le F$ on the resulting integral array. This proves (1).
## 2 · A weighted minor argument

Let $A$ be a domain carrying a non-archimedean absolute value $\alpha$ with zero kernel. Extend $\alpha$ to the fraction field $L$. Equip $A$ with the **zero seminorm** in the [AAC formalism][valued], so the form-mass parameter in a hull inequality may always be set to zero on the logarithmic scale. Let $S,R_1,\ldots,R_m$ be column vectors over $A$ of the same finite length. Given real costs $x,y_1,\ldots,y_m$ and loss $e$, suppose

$$
\alpha(\varphi S)e^{-x}
 \le e^e \max_j \alpha(\varphi R_j)e^{-y_j}
\tag{2}
$$

for every row $\varphi$ over $A$. An empty maximum is zero. Then there are coefficients $c_j\in L$ such that

$$
S=\sum_j c_j R_j,\qquad
\alpha(c_j)\le\exp(x+e-y_j).
\tag{3}
$$

Indeed (2) holds for every row over $L$ by clearing a common denominator. First $S$ belongs to the $L$-span of the $R_j$ by testing its annihilator. The rank-zero case follows immediately. In positive rank $r$ select $r$ coordinate rows injective on the span and use those rows to evaluate determinants of $r$ columns. Choose an independent $r$-tuple $J$ maximizing

$$
\alpha(\det R_J)\exp\left(-\sum_{j\in J} y_j\right).
$$

For $i\in J$ let $\varphi_i$ be the coordinate functional dual to $R_i$ in that basis, extended to the full ambient space. Replacing column $i$ by $R_j$ multiplies the absolute determinant by $\alpha(\varphi_i R_j)$, also in the dependent case. Thus for all $j$,

$$
\alpha(\varphi_i R_j)e^{-y_j}\le e^{-y_i}.
$$

Apply (2) to $\varphi_i$. This gives (3) with $c_i=\varphi_i S$ for $i\in J$ and the remaining coefficients zero. Conversely (3) implies (2) by the ultrametric inequality. No scalar with a prescribed real absolute value was needed.

There is a second proof using elimination that even permits weight zero. This is the proof in [Weighted.lean](lean/V88/Weighted.lean). Write $w_j$ for the coefficient bounds and suppose $S\ne0$. At an index $t$ with $S_t\ne0$ take $i$ maximizing $w_i\alpha(R_{i,t})$. The row test implies this maximum is positive and bounds $\alpha(S_t)$. Project by
$$
L(Z)=Z-r(Z)R_i,\qquad r(Z)=Z_t/R_{i,t}.
$$
Every test on the projected data follows by composition with $L$, and $R_i$ drops out. Solve by induction on the number of columns. Set $c_i=r(S)-\sum_{j\ne i}c_j r(R_j)$. Each term in this last expression is bounded by $w_i$ by the choice of pivot, so the same holds for $c_i$. The zero target needs only zero coefficients. [LogHull](lean/V88/LogHull.lean) translates this to the strict inequalities in AAC, and [IntegralHull](lean/V88/IntegralHull.lean) clears the result back to a certificate over $A$.

One consequence concerns any isometric inclusion of such domains with zero seminorms. A fixed hull on arrays from the smaller domain holds over one if and only if it holds over the other. The possible test images are made with the same zero-one matrices after the same merges. Descent follows by restricting the forms. Ascent follows from (3), which is a valid identity with the same coefficient bounds in the larger fraction field. This also applies to [the asymptotic relation][rel], since the finite lists of alternatives and losses may be used unchanged. For descent from images of lists, choose preimages of the fixed finite list once.

## 3 · A local price satisfies every AAC test over the constant ring

Let $A$ be $O$ with absolute value $\alpha=|\cdot|_v^\lambda$ and zero seminorm. This is a separate choice of valued seminormed ring from the global one. Given a price $P$ satisfying the local rules of [ERH §4.2][erh], define $f(T)=\exp P(T)$ on tensor classes over $A$ using their ordinary arrays. This respects sample renaming and tensor products, and has value one on the unit.

Suppose $(X,x)\preccurlyeq B$ and $f(Y)\le e^y$ on $B$. Fix the finite support of $X$ and of the fixed finite list of alternatives supplied by [the definition][rel], adding one trivial site if empty. Write $w$ for its mean width. For each $\epsilon>0$ the identity merge and full identity array image of $X^{\otimes k}$ give, as in [modular.md §3](modular.md), a list of $m\le\exp(e_k)$ zero-one images $R_j$ of products of $k$ alternatives with costs $y_j$, where $e_k=\epsilon k+D_\epsilon$ may be taken nonnegative. They satisfy (2) with $S=X^{\otimes k}$, cost $kx$ and loss $e_k$, because every form has mass zero. By (3) there is an exact decomposition over $K$.

All local image maps have $v$-integral entries. Thus $P(R_j)\le y_j$ by the local rules. By the scalar law and (3), $P(c_j R_j)\le kx+e_k$. If $X$ is nonzero then $m\ge1$. The ordinary-sum bound [ERH (4.2)][erh] gives

$$
kP(X)\le kx+e_k+w\log m\le kx+(1+w)e_k.
$$

Taking $k\to\infty$ and then $\epsilon\downarrow0$ proves $P(X)\le x$. The zero target satisfies the conclusion directly. This proves that $f$ is an [AAC functional][functional] over $A$, using only additivity on products, local integral monotonicity, the scalar law and the ordinary-sum estimate.

## 4 · Lifting through the ring of real powers

Use the [AAC ring][gauss] $\Omega=O[\mathbb R]$ with zero seminorm and absolute value

$$
\alpha_\Omega\left(\sum_t a_t Y^t\right)=\max_t |a_t|_v^\lambda e^t.
$$

It is a domain, for example by taking the smallest nonzero exponent in each of two factors. The norm is multiplicative by taking the smallest maximizing exponent in each factor. The inclusion $A\hookrightarrow\Omega$ of constants preserves the absolute value. Let $\iota$ be the induced additive map on tensor classes, and let $U$ be the image of the monoid of log bounds of $f$. It contains bounds for all binary wires from a fixed origin, so [`exists_rel_of_wire_le`][bounded] supplies some implied bound on every $\Omega$-tensor. If $(\iota T,y)\preccurlyeq U$, descent in §2 and the functional property of $f$ give $f(T)\le e^y$. Thus [`Functional.exists_comp_eq`][dual] gives a functional $G$ on $\Omega$ with $G\circ\iota=f$.

For integral $T$, (1) gives $f(T)\le F(T)$ since $\max_i|T_i|_v\le 1$. On every binary diagonal the local direct-sum rule gives $P(D_S(2))=W(S)\log 2$, also with repetitions merged, agreeing with the calibrated $F$. These are exactly the two extra requirements in [AAC `LocalFunctional`][local]. The lifted $G$ therefore has the required status, and its restriction gives the original $P$ on every $K$-array by scalar clearing.

[The six cards and more generally readable factors](visible.md) have the same value in every lift of a given price. In particular the finite-place witnesses in any ACH law restricted to $K$ with domination (1) individually admit such lifts for that same calibrated global choice, whenever this choice comes from $F$. The next section provides continuous choices of lifts.

## 5 · A greatest lift and continuity in the price

There is a stronger selection statement. For each fixed $P$ the set of its AAC lifts has a **pointwise greatest member** $G_P$ on $\Omega$. This member depends continuously on $P$ in the pointwise topologies. Thus laws on finite-place prices can be lifted by pushforward without a measurable-selection assumption. This does not imply equality of the different constraints used to select laws.

For a nonzero $\Omega$-array $T$ at a finite nonempty set of sites $S$, write $[Y^u]T^{\otimes k}$ for its coefficient array at exponent $u$. Put $w=W(S)$ and let $m$ be the number of distinct exponents among the entries of $T$. Then

$$
b_k(P,T)=\frac1k\max_u\left(P([Y^u]T^{\otimes k})+u\right),
\quad
\left|\log G_P(T)-b_k(P,T)\right|
 \le \frac{w m\log(k+1)}{k}.
\tag{4}
$$

The maximum can be taken over the finitely many nonzero coefficients. It follows that $G_P(T)$ is determined by the limit of these finite tests.

The [unit substitution proof](characters.md) proves (4), with $m\log(k+1)$ even replaced by the log of the actual number of nonzero coefficient arrays. For comparison see [OpenAI Proposition 2.5][gaussprop] and [the elliptic-curve manuscript pp. 126–127][ellgauss]. The error in (4) is uniform in $P$. Coefficient evaluation and finite maximum are continuous, so this gives continuity coordinate by coordinate, exactly what the pointwise topology requires. At a zero tensor the value is constantly zero.

## 6 · Order, arithmetic towers and scale

Let $R(G)$ be restriction to $K$ with scalar clearing, and let $S(P)=G_P$. The coefficient formula (4) makes $S$ order-preserving. Consequently
$$
R(G)\le P\quad\Longleftrightarrow\quad G\le S(P),
\qquad R(S(P))=P.
\tag{5}
$$
In the forward direction use $G\le S(R(G))$ and monotonicity of $S$. For the reverse direction restrict the inequality. Thus restriction and greatest lift form a Galois connection. In particular $S$ embeds the ordered space of local prices and $S\circ R$ is an extensive, order-preserving idempotent on AAC local lifts.

For any nonzero $\Omega$-tensor $T$ we obtain the envelope identity
$$
\sup_G\log G(T)=
\lim_{k\to\infty}\frac1k\max_u
 \left(B_v([Y^u]T^{\otimes k})+u\right),
\tag{6}
$$
where $B_v(U)=\sup_P P(U)$ on constant arrays, for a nonempty family of admissible prices and all their lifts. Indeed the supremum on the left can be taken over the greatest lifts. The error in (4) is uniform, and the supremum over $P$ commutes with the finite coefficient maximum. This equality does not assume that one $P$ maximizes every constant tensor.

For compatible global witnesses and local prices in an extension of number fields, the greatest lifts agree on every array from the smaller ring of real powers. This follows directly by applying (4) coefficientwise. Thus a compatible family of random prices lifts compatibly over all levels, when such a law is given. [Global extensions](ground.md) are a separate issue.

Finally for $P_\lambda(T;x)=\lambda P_1(T;x/\lambda)$ let $\tau_{1/\lambda}$ apply $Y^u\mapsto Y^{u/\lambda}$ to each entry of the array, leaving constants unchanged. Substituting in (4) gives
$$
\log G_{P_\lambda}(T;x)
=\lambda\log G_{P_1}(\tau_{1/\lambda}T;x/\lambda).
$$
The values on any fixed tensor are continuous in $\lambda>0$, using the movement bound inside the finite coefficient maxima and their uniform error (4). These assertions use a homogeneous global witness so that the rescaled prices still obey (1).


[ellgauss]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=126
[gaussprop]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=15
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[valued]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Scalars.lean#L19-L65
[local]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Rank/MatrixLayout.lean#L308-L328
[rel]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L86-L108
[functional]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L94-L117
[gauss]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/RealPowers.lean#L31-L74
[bounded]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L59-L76
[dual]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L246-L268
[scalar]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L184-L187
[monotone]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L51-L68
[sum]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L284-L299

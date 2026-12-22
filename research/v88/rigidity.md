# V88 · An exact Euclidean coordinate system for the AAC plane

LOCALMAP-088, CROSSING-088, FIXED-088 and GEOMETRIC-088. **Scope.** The [joint Lean replay](lean/README.md) includes the integral local operations, the shifted crossing inequality, the parallelogram law, the exact normalized norm and the fixed-map transfer on duplicated reports. The broader statements on geometric functionals and field extensions in §§4–5 are hand proofs for review.

OpenAI's [integral shifted crossing theorem][crossing] and [norm rigidity lemma][rigid] in *Euclidean geometry in the asymptotic spectrum of tensors* (ETG) are central here. ETG §4.1 credits an Anthropic crossing construction and Khoruzhii's integral construction. The question is whether the argument applies to the ring-valued, weighted-sample setup in the [AAC sources][functional]. The local matrix observation already appears in the upstream [comment on `Functional`][remark]. This is a deduction from those sources, with no priority claim.

**Statement.** Let $R$ be any AAC [`ValuedSeminormedRing`][ring], write $|c|$ for its nonarchimedean `abv`, and let $F$ be any [`Tensor.GeodesicFunctional R`][basic]. Its wire norm $N$ on the *given* plane satisfies

$$
N(x+y)^2+N(x-y)^2=2N(x)^2+2N(y)^2 .
\tag{1}
$$

In particular a single real linear isometry from the Euclidean plane to this normed plane works for every configuration at once. If $F$ has the AAC [`IsCurved` normalization][curved], the formula in the original coordinates is

$$
N(x,y)=\sqrt{2x^2+y^2},\qquad C(s,r)=(s/\sqrt 2,r),\qquad N(Cv)=\|v\|_2.
\tag{2}
$$

Neither homogeneity of general tensor prices nor a change of coefficient field enters (1). Sections 4–5 give an additional consequence in characteristic zero. For $R=\mathcal O_K$ and $F$ homogeneous, the calibrated log values give one geometric tensor functional in the sense of [ERH §§4.1–4.2][erh] over $K$, simultaneously on all finite inputs. The [AAC existence theorem][exists] supplies such a curved homogeneous $F$ for each number field. This establishes compatibility of the geometric axioms. The choice of an adelic witness in [ERH Theorem 4.2][adelic] is a separate question.

## 1 · What is a local restriction in these definitions?

Take a nonempty finite set $V$ of slots at positions $y:V\to\mathbb R^2$. Work with $F_y=F.\mathrm{comap}(y)$, a [functional on the finite slot set][laws]. The slots are abstract labels, so the positions may coincide. Pushing along $y$ merges coincident legs. The following argument in fact works for any AAC functional on $V$.

The [sample model][samples] specifies a finite set $\Omega$, weights $\mu:\Omega\to R$ and one partition $\kappa_v$ of $\Omega$ per slot. The array entry at a tuple of parts is the sum of weights having that tuple. Every ordinary finite array has such a presentation by the full Cartesian product of basis index sets, coordinate partitions and weights given by the entries, including zero entries. [Products, powers and merging][classes] correspond to Kronecker products, Kronecker powers and grouping the indices over each fibre. In particular grouping does not sum distinct basis tuples.

Here is why array equalities suffice even though a tensor class only quotients by renaming samples. For any $g:V\to W$, and any finite output set $A$ with partitions $\tau_w$, the [test images][images] after merging are precisely

$$
S(a)=\sum_{i} T(i)
  \prod_{w\in g(V)} P_w\big([a]_{\tau_w},i_{g^{-1}(w)}\big)\,b(a).
\tag{3}
$$

Each $P_w$ is a zero-one matrix. The extra indicator $b(a)$ imposes the tests at slots outside $g(V)$, where only the output part is visible. If $W$ is infinite, this indicator is the conjunction of all those tests. Indeed the [box condition][boxes] says that a pair of output and sample belongs exactly when each of its local pairs of parts is allowed. One may take as allowed pairs the projections of the box. Conversely any conjunction of such tests defines a box. Summing over samples having each joint tuple gives (3). A tuple absent from the sample space has weight zero, so an arbitrary extension of the corresponding local tests to missing indices leaves (3) unchanged. This works also after any merge. Hence identical arrays up to naming coordinates and zero padding have the same test images in both directions. They have the same functional value by [monotonicity][monotone]. Trivial slots are harmless since a partition into one part is already what an absent slot contributes under push.

**Local matrix lemma.** Let $B=(\bigotimes_{v\in V}M_v)T$ be an ordinary local restriction with finite matrices over $R$ such that $|(M_v)_{ji}|\le 1$. Then

$$
F_y(B)\le F_y(T).
\tag{4}
$$

A single zero-one image need not give simulation. Composing two zero-one matrices can create a $2$. We therefore verify the [hull test][hull] on *all* powers, including all postcompositions.

Fix $k\ge 1$, merge along any $g$ and choose any test image $S$ of $B^{\otimes k}$ as in (3). Up to ordering local coordinates, the matrix acting on each merged leg of $T^{\otimes k}$ is

$$
Q_w=P_w\left(\bigotimes_{v\in g^{-1}(w)} M_v^{\otimes k}\right).
\tag{5}
$$

The row index is $[a]_{\tau_w}$. Even a very large choice of $A$ does not increase the number of summands in a single entry of (5). For $D=\prod_v\max(1,\#\mathrm{rows}(M_v))$, that number is at most $D^k$. Each summand is a monomial in a fixed list of $m$ matrix entries, with exponents between $0$ and $k$ when the entries are labelled separately by matrix and position. Thus at most $(k+1)^m$ formal monomials occur. For each monomial its multiplicity matrix has ordinary nonnegative integer entries at most $D^k$. Expand each multiplicity entry in base two. Collecting equal bits expresses $Q_w$ as a sum of at most

$$
(k+1)^m(1+\lfloor k\log_2 D\rfloor)
$$

zero-one matrices times coefficients $2^j$ times monomials in $R$. This identity maps into $R$ in any characteristic. Every coefficient has absolute value at most one by multiplicativity and [`abv_intCast_le_one`][ring]. For integer matrices alone one can instead expand the signed entries of (5) in binary, since each is bounded in ordinary magnitude by a fixed exponential in $k$.

Distribute the products over at most $|V|$ nonempty fibres. Keep all outside tests unchanged. We have

$$
S=\sum_{j\in J}c_j R_j,\qquad |c_j|\le 1,\qquad \#J\le P(k)
$$

for a fixed polynomial $P$, where each $R_j$ is a genuine test image of $T^{\otimes k}$ for the *same* $g,\tau$. This construction depends on $S$, never on the subsequently tested form. For every $R$-valued form $\varphi$ the ultrametric inequality gives

$$
|\varphi\cdot S|\le\max_j|\varphi\cdot R_j|.
$$

The list may include a zero image to be nonempty. This works at every mass bound on $\varphi$, since we used only `abv`. The seminorm controlling the form's mass need not bound any of the matrix entries.

For $k=0$ both powers are the unit. For each $\epsilon>0$ choose $D_\epsilon\ge 0$ large enough that $P(k)\le\exp(\epsilon k+D_\epsilon)$ for every positive $k$. The displayed inequality implies exactly `ImagesInHull` with exponent $\epsilon$, loss $\epsilon k+D_\epsilon$ and both log bounds zero. In its strict-threshold formulation, if every term is below $\exp(t)$, the left side is below that same threshold and hence below $\exp(t+\epsilon k+D_\epsilon+\epsilon c)$ for $c\ge0$. This proves

$$
(B,0)\preccurlyeq\{(T,0)\}
$$

by [`IsAsympRestriction`][asymp]. Apply [`IsAsympMonotone.le_mul_exp`][monotone] with multiplier $F_y(T)\ge0$. This gives (4), including when $F_y(T)=0$.

For use below, the [wire formula][wire] is $F(E_{ab}(d))=d^{N(a-b)}$ for $d\ge1$. Also [`apply_sum_le`][sum] gives for $m\ge1$ arrays on common spaces

$$
F_y\left(\sum_{j=1}^m T_j\right)\le m^{\rho_y}\max_j F_y(T_j),\qquad
\rho_y=F.\mathrm{ghzRate}(y).
\tag{6}
$$

Indeed use the same Cartesian sample presentation and partitions for all summands, with only the weights changing. The exponent is a fixed finite number depending on the positions and $F$, independent of the array dimensions.


### A shorter route through the actual Lean definitions

The [local multiplier proof](lean/V88/Local.lean) avoids general matrix products. If $f(s)$ is known at slot $v$ and $|f(s)|\le 1$, then replacing weights $\mu(s)$ by $f(s)\mu(s)$ cannot raise the value. In a $k$th power, sort the sample words by $\prod_i f(s_i)$. This product is invariant under permutations. Thus at most $(k+1)^{|\Omega|}$ values occur. Each part can be selected at $v$ by a box test (`IsSimulatedBy.of_eq`). Multiply it by its common scalar, at cost at most one by `apply_scalar_le`. The sum bound (6) incurs only a polynomial factor in $k$. Take $k$th roots. The proof uses the method of types also used in [AAC's layout comparison](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/Comparison.lean#L86-L111).

To [apply a matrix](lean/V88/Matrix.lean) at $v$, append a free vector of ones at $v$ indexed by the output coordinate, multiply by the matrix entry read there, then forget the old index at $v$. The sample presentation still keeps distinct sample names. Their weights sum whenever the remaining joint tuple agrees, by (3). For the [crossing network](lean/V88/Network.lean) the two multipliers are followed by explicit sums over the internal index using `IsSimulatedBy.of_sum_fiber`. The proof does not need to assume that arbitrary matrix multiplication preserves the zero-one condition.

### Finite and limiting charges

[Crossing.lean](lean/V88/Crossing.lean) evaluates the two integer matrices supplied by the [OpenAI factorization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean#L189-L203). [Rates.lean](lean/V88/Rates.lean) uses the [shifted dimensions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Energy.lean#L677-L686) with the coefficient identity from Extraction. It allows **arbitrary** centers at the two cuts. The specialization to opposite centers below suffices.

## 2 · Two crossing wires on the given plane

Fix positive $t,u$, put $S=t^2+u^2$ and let $-S<\delta<S$. The external input is [ETG Theorem 4.1, pp. 16–19][crossing]. It supplies a sequence of identities

$$
E_{X^+X^-}(d_X)\otimes E_{Y^+Y^-}(d_Y)=T_++T_-,
\qquad \log_2 d_X=nt+o(n),\quad \log_2 d_Y=nu+o(n).
$$

For $\sigma=\pm1$ the tensor $T_\sigma$ has a matrix factorization across
$X^+Y^\sigma \mid X^-Y^{-\sigma}$ with an internal index of size $r_\sigma$ satisfying

$$
\log_2 r_\sigma\le n\sqrt{S+\sigma\delta}+o(n).
$$

A zero term admits padding to internal dimension one. Crucially, the theorem gives the identities **and both factorizations over the integers**. Every equation therefore holds under the canonical map $\mathbb Z\to R$. No field extension, division or claim about preserving a matrix rank is needed.

Choose $N$-unit vectors $x,y,z_+,z_-$ and $h>0$. Place the terminals at $x,-x,y,-y$ respectively. For sign $\sigma$ put two auxiliary slots at $hz_\sigma,-hz_\sigma$. Use a single slot set containing all four terminals and both pairs of auxiliaries. Give unused slots dimension one. The two terminals $X^+,Y^\sigma$ connect to $hz_\sigma$ by wires of dimensions $d_X,d_Y$. Connect their opposites to $-hz_\sigma$ the same way, and join the two auxiliary slots by a wire of dimension $r_\sigma$. If the factorization reads

$$
T_\sigma(i,j,i',j')=\sum_{\ell=1}^{r_\sigma}
L_\sigma(i,j,\ell)\,R_\sigma(\ell,i',j'),
$$

the two auxiliary local maps are rows with entries $L_\sigma(i,j,\ell)$ and $R_\sigma(\ell,i',j')$ respectively. Their outputs are trivial slots. Equation (4) applies because these entries are images of integers. Products multiply functional values by [the functional laws][laws]. The resulting bound is

$$
F(T_\sigma)\le
d_X^{2N(x-hz_\sigma)}d_Y^{2N(\sigma y-hz_\sigma)} r_\sigma^{2h}.
$$

Apply (6) to the two terms. The left side for the sum is the strictly positive $d_X^2 d_Y^2$. The right side is bounded by $2^\rho$ times the maximum of the two positive expressions just displayed. Take base-two logarithms of this inequality and divide by $2n$. With all positions held fixed, the overhead $\rho/(2n)$ tends to zero. This proves

$$
t+u\le \max_{\sigma=\pm1}\left\{
tN(x-hz_\sigma)+uN(\sigma y-hz_\sigma)+h\sqrt{S+\sigma\delta}
\right\}.
\tag{7}
$$

There are two distinct power arguments here. For *each fixed* crossing network at size $n$, (4) already holds exactly, proved using the separate auxiliary powers $k$. The size of that proof's polynomial may depend arbitrarily on $n$. In (7) only the fixed exponent of (6) remains. Neither $F$ nor its norm is varied or rescaled along this sequence.

## 3 · Why the norm is quadratic

We include the argument of [ETG Lemma 4.2, pp. 19–20][rigid] to make its hypotheses explicit. Write $N^*$ for the dual norm. Take unit $x,y$ at which $N$ is differentiable and let $f,g$ be its derivatives there. These are unit covectors because the norm is 1-Lipschitz in its own metric and the radial derivative at a unit vector is one. Set $A_\sigma=N^*(tf+\sigma ug)$. Suppose

$$
A_+^2+A_-^2>2S.
$$

Both $A_\sigma^2$ are at most $(t+u)^2\le2S$, so both are positive and we can choose

$$
S-A_-^2<\delta<A_+^2-S,\qquad -S<\delta<S.
$$

Choose a unit vector $z_\sigma$ maximizing $(tf+\sigma ug)(z_\sigma)$, possible by compactness. The derivative at $-y$ is $-g$. Consequently the two entries of the maximum in (7) are, as $h\downarrow0$,

$$
t+u+h\left(\sqrt{S+\sigma\delta}-A_\sigma\right)+o(h).
$$

Both linear terms are negative, which contradicts (7) for sufficiently small $h$. Thus

$$
N^*(tf+ug)^2+N^*(tf-ug)^2\le 2(t^2+u^2).
\tag{8}
$$

The derivatives at smooth unit vectors have closed convex hull the dual unit ball. In detail the norm is Euclidean-Lipschitz in finite dimension, so differentiability points are dense by Rademacher's theorem. Positive radial normalization preserves the derivative. For any unit $v$ take smooth unit $v_j\to v$ with derivatives $f_j$. Then $f_j(v)\ge1-N(v-v_j)$, so the support function of the closed convex hull agrees with that of the dual ball in every direction. Separation identifies the two convex sets. The left side of (8) is jointly convex and continuous in $f,g$. Taking products of convex combinations and then limits extends (8) to the entire pair of dual unit balls. Scaling $t,u$ to the norms of arbitrary nonzero covectors $a,b$, with zero cases immediate, proves

$$
N^*(a+b)^2+N^*(a-b)^2\le2N^*(a)^2+2N^*(b)^2.
$$

Applying this to $a+b,a-b$ gives the reverse inequality. The parallelogram law and real polarization give an inner product on the dual. Finite-dimensional duality makes the original norm an inner-product norm too, proving (1).

In the AAC normalization write $N(x,y)^2=Ax^2+2Bxy+Dy^2$. By [`IsCurved`][curved], $D=1$ and $y(N(1,y)-y)\to1$ as $y\to+\infty$. Hence

$$
A+2By=(N(1,y)-y)(N(1,y)+y)\ \longrightarrow\ 2.
$$

Thus $B=0$ and $A=2$, proving (2) exactly. No assumption of rotational symmetry of general tensor prices follows from the norm calculation.


**Formal route to (2).** [Rigidity.lean](lean/V88/Rigidity.lean) supplies the eight positions to the limiting bound and invokes the [OpenAI theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Rigidity.lean#L332-L344) on the normed space built from the norm of $F$. [Metric.lean](lean/V88/Metric.lean) avoids any coordinate choice of an inner product. Put $R_x(y)=N(x,y)^2-y^2$. The curvature limit gives $R_x(y)\to2x^2$ at $+\infty$, since
$$
R_x(y)=2y(N(x,y)-y)+(N(x,y)-y)^2.
$$
Apply (1) at $(x,y+t),(0,t)$. We obtain $R_x(y)=2R_x(y+t)-R_x(y+2t)$. Let $t$ tend to infinity. [Fixed.lean](lean/V88/Fixed.lean) now places the actual OpenAI Euclidean points by a single map $C$. Its `agreement` theorem compares all V87 balanced duplicated reports for all triangles. For the unmodified two reports `common_bound` matches every quotation (2) of [the relay note](relay.md), with the same $z$ on both sides after applying $C$.

**A failed model.** Even without differentiating, one can see why the norm $\nu_{1/2}$ in [directions §3](directions.md) cannot arise here. Take $x=e_1,y=e_2,t=u=1,\delta=0$, with positive and negative centers $(1,\pm1)/32$. The two expressions in (7) are equal to
$$
 2\big((1-h)^4+(1-h)^2h^2+h^4\big)^{1/4}+12^{1/4}h,\qquad h=1/32 .
$$
Each is below $2(0.9691)+1.862/32<2$, as checked by fourth powers. It is the tensor rules that rule out this norm. For contrast, for **fixed uncalibrated coordinates** the curved norm in (2) is anisotropic. Averaging over rotations as in V87 poses a different problem.

## 4 · From a global AAC witness to a geometric tensor functional

This section assumes $R=\mathcal O_K$ for a number field $K$. Its [valuation is trivial on nonzero entries][ring]. Fix a linear isometry $C$ from the Euclidean plane to the plane of $F$, and evaluate all slots placed at $x_i$ by putting them at $Cx_i$ in AAC.

**Scalars.** By [`apply_scalar_le`][scalar], $F(c)\le1$ for nonzero $c$ and $F(0_{\rm array})=0$. Conversely every image $S$ of the unit's $k$th power corresponds with the identical box to the image $c^kS$ of the $k$th power of scalar $c$. For any form $\varphi$, $|\varphi\cdot(c^kS)|=|\varphi\cdot S|$. The one-term hull comparison with zero log bounds gives $(1,0)\preccurlyeq\{(c,0)\}$ in ordinary tensor notation, hence $1\le F(c)$. Thus $F(c)=1$ for every nonzero scalar. The notation distinguishes the zero array from the AAC additive identity, which is the scalar one. [Multiplication of weights by a scalar][classes] multiplies the functional value by the scalar's value. Every nonzero array has value at least one by projecting onto a nonzero entry in (4). A zero array has value zero by multiplying any array of that shape by scalar zero.

**Clearing denominators.** For a $K$-array $T$ put $G(T)=F(dT)$ at the calibrated sites, where $0\ne d\in R$ makes $dT$ integral. This is independent of $d$ by comparing $dT$ and $d'T$ after multiplication by $d'$ and $d$. It is invariant under nonzero scalar multiplication over $K$ and multiplicative on products by using the product of clearing denominators. A local $K$-matrix can be multiplied by a nonzero integral denominator to become a matrix over $R$. All such integral matrices satisfy (4). Clearing denominators on the source and each local matrix therefore proves monotonicity of $G$ under arbitrary local $K$-linear maps. These operations apply at the grouped positions, so they include maps on all legs meeting at one point. They also show that all coordinate identifications permitted in [ERH §4.1][erh] are respected. Equation (6) holds over $K$ by taking a common denominator for the finite list.

**Direct sums.** Fix a finite nonempty set $U$ of distinct sites and put $\rho=\log_2 G(\Delta_U(2))$, where $\Delta_U(r)$ is the common $r$-label. By [`comap_ghz`][wire], $G(\Delta_U(r))=r^\rho$ for $r\ge1$. Restriction to any pair gives $\rho\ge\operatorname{diam}(U)$ in the calibrated geometry. A nonzero tensor on one site has value one since it is locally interconvertible with a nonzero scalar. This handles the direct-sum rule when $\rho=0$.

For $\rho>0$ the precise law is

$$
G(A\oplus_U B)^{1/\rho}=G(A)^{1/\rho}+G(B)^{1/\rho}.
\tag{9}
$$

This is the finite-array argument of [ETG §2.2][spectral], also present in [AAC `size_indexed`][indexed]. In $(A\oplus_U B)^{\otimes k}$ group words by the number $j$ of $A$ factors. The direct sum of words of one type is, up to local relabelling and zero padding,

$$
\Delta_U\left(\binom{k}{j}\right)\otimes A^{\otimes j}\otimes B^{\otimes(k-j)}.
$$

Every site knows its block word, so the rearrangement of tensor coordinates can be applied separately in each block. This type is a restriction of the full power by selecting the allowed blocks, and the full power is an ordinary sum of $k+1$ such types. By (6), the $1/\rho$ power of its value lies between the largest term of the numerical binomial expansion of
$(G(A)^{1/\rho}+G(B)^{1/\rho})^k$ and $k+1$ times that largest term. The binomial sum itself lies between the same bounds. Taking $k$th roots proves (9), including zeros by treating the all-zero case separately. The argument allows arbitrary dimensions and a common padding by trivial legs at missing sites.

It follows that $G^{1/\rho}$ is a spectral point over $K$ on every fixed $U$ of positive diameter, and $\log_2G$ is one compatible price system in the sense of [ETG §2.2][spectral]. Its binary wire distances are Euclidean. Thus [ETG Theorem 5.3, pp. 25–26][width] gives

$$
\rho=W(U)=\tfrac12\operatorname{perim}(\operatorname{conv}U)
$$

with the segment counted twice. Theorem 5.3 identifies the diagonal price of the given system, including in its final passage from homogeneous endpoint prices to the original price. In the homogeneous case the same planar identification follows from [V87 §3](../v87/translation.md) after applying $C$.

**The geometric rules.** Put $p(T)=\log G(T)$ with natural logarithm and $p(0)=-\infty$. Equation (9) yields the full $\mathrm{soft}_{W(U)}$ law of [ERH §4.2][erh]. On one site the law is the maximum. Additivity on products and monotonicity under local restrictions were proved above. A wire of dimension $r$ and length $\ell$ contributes $\ell\log r$. Moving each leg one at a time by a wire followed by contraction, and reversing the moves, gives
$|p(T;x)-p(T;y)|\le\sum_i\|x_i-y_i\|_2\log r_i$ for nonzero tensors. Joint convexity follows directly from [AAC `comap_le_rpow_mul_rpow`][convex] with a fixed denominator for $T$ and the linearity of $C$. If $F$ satisfies [`IsHomogeneous`][homogeneous], that law likewise gives $p(T;tx)=t\,p(T;x)$ for $t>0$. This is precisely an ERH geometric tensor functional over $K$.

## 5 · Optional extension of the geometric comparison

Assume the homogeneity just used, and fix any field extension $K\subseteq L$. In particular one may take an algebraic closure. [ETG Lemma 2.3, pp. 10–11][change] allows a spectral point on any **fixed** finite site set to be extended to $L$ preserving all evaluations on $K$-tensors. The following compactness step keeps the extension consistent across site sets.

For every finite $U$ of positive diameter take the compact space of spectral points on $U$ over $L$ agreeing on all $K$-tensors with $G^{1/W(U)}$. These spaces are nonempty by that lemma. Impose closed compatibility equations on their product. For $U\subset V$ they ask that evaluation on $U$ raised to $W(U)$ equal evaluation on $V$ raised to $W(V)$ after trivial extension of the tensor. Every finite collection is satisfiable by choosing an extension on the union of the finitely many sets. Its restriction to $U$ normalized by the power $W(V_{\rm union})/W(U)$ is a spectral point by [ETG §2.2][spectral], since $\Delta_U(2)$ is defined over $K$. This satisfies the required equations simultaneously. Product compactness gives a compatible family everywhere. Scalar and singleton prices are necessarily zero for nonzero tensors. The resulting plane is a spectral flat over $L$ with exactly the original prices on $K$-tensors.

If needed take the positive-dilation limit of [ETG Lemma 5.1, p. 23][limit], in natural logarithms $p_\infty(T;x)=\lim_{t\to\infty}p_L(T;tx)/t$ for nonzero tensors. Convexity, the zero price at the origin and the wire movement bound give existence, and the rescaled prices have unchanged diagonal width at all scales. The geometric rules pass to the limit. Every $K$-price stays unchanged by the assumed homogeneity. This optional extension is the only use here of a change to a larger coefficient field or a dilation limit. It does not establish that the extended functional is the witness of any specific adelic theorem, that it is unique on general tensors, or that different original AAC witnesses agree outside independently determined price classes.


[functional]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean
[remark]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L94-L102
[monotone]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L51-L68
[laws]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L112-L167
[scalar]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L184-L187
[wire]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L200-L230
[sum]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L284-L299
[ring]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Scalars.lean#L24-L51
[basic]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Basic.lean#L79-L88
[convex]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Basic.lean#L110-L116
[homogeneous]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Basic.lean#L136-L142
[curved]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Basic.lean#L178-L188
[exists]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L128-L136
[samples]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Image.lean#L37-L61
[boxes]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Image.lean#L72-L80
[images]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Image.lean#L193-L217
[classes]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/AsymptoticSpectrum/Tensor/Classes.lean#L110-L155
[hull]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Hull.lean#L107-L120
[asymp]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/AsymptoticRestriction.lean#L86-L108
[indexed]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/Sums.lean#L84-L150
[crossing]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=16
[rigid]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=19
[width]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25
[spectral]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=8
[change]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=10
[limit]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=23
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=27
[adelic]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29

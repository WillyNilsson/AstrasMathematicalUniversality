# V88 · Extending an individual local price and keeping the geometry

**Status.** Hand theorem for review. The underlying change-of-ring equivalence and the abstract functional extension are in [Change](lean/V88/Change.lean) and [Extend](lean/V88/Extend.lean). The finite-place correspondence and the trace and limit steps below are mathematical arguments. The trace encoding and separation are adapted from [Rodgers R2 Lemma 4.4 and Proposition 4.5][r4]. The new issue for comparison here is that a **specified nontrivial valuation** must also be retained. [Field laws](fieldlaws.md) uses the result to transfer a prescribed family of probabilities.

## 1 · Local extension before imposing a global majorant

Let $L/K$ be a finite Galois extension of number fields, $\Gamma=\operatorname{Gal}(L/K)$, $d=|\Gamma|$. Take a finite place $v$ of $K$, $w\mid v$ in $L$, and fix $\lambda>0$. Use absolute values with $|a|_w=|a|_v$ on $K$. Write $D_w=\{\sigma\in\Gamma:\sigma w=w\}$, where $|a|_{\sigma w}=|\sigma^{-1}a|_w$.

By a local price **before domination** we mean a log price on all placed tensors over the indicated field with the finite-place algebraic rules of [ERH §4.2][erh]. It takes $-\infty$ at zero, is finite off zero, is additive on products, has scalar rule $\lambda\log|\cdot|$, is monotone under integral point maps for this absolute value, and has the prescribed direct sums at half perimeter $G(S)$ on each support, using the maximum at zero width. The usual grouping and trivial-leg conventions apply. Folding gives the ordinary sum inequality. No global $H$ has yet been used.

**Local extension.** Every such $P$ on $K$ extends to a local price $Q$ on $L$ at **each prescribed** $w\mid v$. Any two extensions at the same $w$ differ by a **single** substitution $X\mapsto\sigma X$ for some $\sigma\in D_w$, simultaneously for all tensors and placements.

For existence, use the valued rings $K\hookrightarrow L$ themselves, with absolute values $|\cdot|_v^\lambda,|\cdot|_w^\lambda$ and **zero** seminorms. By [finite §§2–3](finite.md) the exponential is a functional in AAC's sense. The proof uses just the local algebraic rules, and works for fields. Apply [Change.relation](lean/V88/Change.lean) and [Change.extend](lean/V88/Extend.lean) on the nonempty set of all plane sites. The hypotheses are faithfulness on the smaller field and isometry on scalars. The result retains every old array, including every shared label. The scalar, matrix and direct sum argument of [finite §1](finite.md), or the [field price construction](price.md), gives the local price on $L$ at $w$.

## 2 · Identifying what a ground price remembers

For $X$ on a finite nonempty site set $S$, use a fixed $K$-basis $(e_j)$ of $L$, integral over the rational integers, and one additional basis index at every site. Put
$$
 \operatorname{Enc}(X)_{(i_x,j_x)_{x\in S}}
 = \operatorname{Tr}_{L/K}\!\left(X_{(i_x)}\prod_{x\in S}e_{j_x}\right).
\tag{1}
$$
This is over $K$. Over $L$ it is obtained from the direct sum of $\sigma X$ for all $\sigma\in\Gamma$ by applying the tag matrix $(\sigma e_j)_{j,\sigma}$ at every site. The matrix is invertible by separability. Both directions cost bounded amounts under local prices by clearing a largest matrix entry. Thus, for any extension $Q$ of $P$,
$$
 P(\operatorname{Enc}(X))
 =\max_{\sigma\in\Gamma} Q(\sigma X)+O(1).
\tag{2}
$$
The error depends on $S$, the basis, place and rate, **not** on the alphabets, entries or the price. It includes at most $G(S)\log d$ from the direct sum. There is just one basis index per site for an entire powered tensor.

For fixed $X\ne0$, choose $a\in O_L$ with $|a|_w=1$ and arbitrarily small absolute values at all other places over $v$ by the Chinese remainder theorem. Use $a^m X^m$ in (2). For $\sigma\in D_w$ the scalar shift is zero. For all other $\sigma$ it can be made sufficiently negative per copy to exclude them from the maximum. This gives
$$
 \lim_{m\to\infty}\frac{P(\operatorname{Enc}((aX)^m))}{m}
 =\max_{\sigma\in D_w} Q(\sigma X)
\tag{3}
$$
for all sufficiently deep choices of $a$. To compare two extensions, choose one $a$ deep enough for both. Thus their orbit maxima coincide on all $X$.

To pass from maxima to **one** common substitution, take the finite union of the two orbits of functions. For every distinct pair choose a nonzero tensor on which they differ. Some product of these tensors with positive integer multiplicities separates all distinct functions at once. Indeed each bad choice lies on a proper hyperplane by product additivity. Test multiplicities $(1,t,t^2,\ldots)$ for large integers $t$. If there are no distinct pairs there is nothing to prove. Otherwise the common maximum at this product belongs to the same function in both orbits. The orbits therefore coincide. This proves §1. It is important that the maximization in (3) uses $D_w$ rather than the whole group.

## 3 · The slope at large placements

Every local price before domination has a homogeneous geometric log functional
$$
 Q^\infty(X;y)=\lim_{t\to\infty}t^{-1}Q(X;ty).
\tag{4}
$$
Indeed, the associated AAC functional has Euclidean wire metric by the shared labels. [AAC convexity][convex] along segments gives convexity in all positions. At zero positions $Q(X;0)=\lambda\log N_w(X)$ for the maximum entry norm $N_w$, by projection and the reverse column map. Thus the chord slopes from zero are increasing. They are bounded by $G(S)\log r$ by coordinate expansion with $r$ entries and the ordinary sum rule. They are nonnegative by projection. Translation invariance also follows by convexity along common translations and these position-independent bounds on a translated format.

Products pass to the limit. The direct sum passes to the limit after scaling the width by $t$. A local matrix with arbitrary coefficients costs at most a fixed scalar shift by dividing out a largest entry. This shift vanishes after division by $t$, giving the global restriction rule. Scalar invariance, positive homogeneity and the geometric conventions follow. In particular for any homogeneous geometry $h$ over $L$,
$$
 \boxed{Q(X;y)\le h(X;y)+\lambda\log N_w(X)\text{ for all }X,y
 \quad\Longleftrightarrow\quad Q^\infty\le h.}
\tag{5}
$$
One direction follows by dilation. In the other, the chord slope at one is bounded by the limiting slope. The comparison holds for arbitrary finite alphabets and all placements.

## 4 · An exact compatibility condition

Fix a homogeneous geometric $h$ on $L$ and write $H=h|_K$. For a given local $P$ on $K$ with $P^\infty\le H$, pick **any** extension $Q$ at $w$ as in §1. Then
$$
 \boxed{\begin{gathered}
 P\ \text{has an extension at }w\text{ dominated by }h+\lambda\log N_w\\
 \Longleftrightarrow\
 Q^\infty\circ\sigma\le h\quad\text{for some }\sigma\in D_w .
 \end{gathered}}
\tag{6}
$$
This is immediate from (5) and the orbit result. A negative answer is certified by finitely many strict violations, one for each $\sigma$. Each violation of the limit bound is witnessed at finite dilation by (5). If $h$ is invariant under $\Gamma$ then every extension works. Indeed, apply $P^\infty\le H$ to (1). For ordinary geometries the tag maps are free in both directions. Hence the soft sum of the $Q^\infty(\sigma X)$ is bounded by the soft sum of $h(\sigma X)$. Apply this to powers, divide by the power and take maxima in the limit. Invariance makes the latter maximum $h(X)$.

Call a price **calibrated at infinity** for $H$ here if $P^\infty=H$. This describes large spatial dilation at a finite place. It is different from an archimedean place. For such a price an extension with $Q^\infty=h$ always exists at **some** $w\mid v$. Indeed $Q^\infty$ and $h$ are two geometries on $L$ with the same restriction to $K$. Apply (2) to tensor powers with ordinary geometries, for which the tag maps cost zero. Equality of the ground values gives equality of the two full $\Gamma$-orbit maxima. By the separating-product proof of §2 they differ by a single $\Gamma$-substitution. Transport the place along with it. Moreover if a compatible extension satisfies only $Q^\infty\le h$, it actually has $Q^\infty=h$. A conjugate cannot lie strictly below $h$ on all inputs in the pointwise order, by cycling a finite-order substitution.

Let $J=\{\sigma\in\Gamma:h\circ\sigma=h\}$. For a calibrated $P$ all compatible pairs $(w,Q)$ form **one $J$-orbit** under
$$
 \sigma\cdot(w,Q)=(\sigma w,Q\circ\sigma^{-1}).
\tag{7}
$$
To compare two pairs, first transport one place to the other by some $\Gamma$-element. Use §1 at their common place. The resulting single element of $\Gamma$ relates their limiting geometries, both equal to $h$, so belongs to $J$. Conversely every such translate is compatible. This proves the assertion. Thus the sets of calibrated ground prices obtained by restriction from different $J$-orbits of places are disjoint, and their union is the entire calibrated ground class.

## 5 · Scope of the orbit argument

* For a **trivial** absolute value there is no distinguished finite place. The whole group occurs in the trace maximization, and the geometric extension statement is the one in [R2 §4][r4]. A scalar cutoff at a chosen place would have no meaning.
* For a nontrivial finite place the correspondence with AAC local functionals in [finite](finite.md) applies when the global bound is the one associated to that AAC witness. The orbit theorem describes restrictions to coefficient fields. It does not assert uniqueness of extensions to the real-power ring.
* Calibration holds almost surely for any family of price laws satisfying the expected product comparison, as proved in [field laws](fieldlaws.md). It is **not assumed for every point** of a support or every maximizing price. An assumption of minimality among modular or AAC functionals alone does not justify replacing (6) by equality. The limiting geometry has so far only been proved to be geometric.

[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[convex]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Convexity.lean#L264-L311

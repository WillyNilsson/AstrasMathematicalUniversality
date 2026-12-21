# V88 · Lifting a specified family of finite-place laws

**Status.** Hand theorem for review. The [individual extension result](localorbit.md) is used first. We then transfer an expected arithmetic inequality by a trace with a tensor separating the conjugate geometries. This adapts the method of [Rodgers R2 §4][r4]. [R2 §5][r5] supplies compatible families by selection, restriction and symmetry. Here the input **already includes the laws downstairs**. The first theorem is only about finite places with an ordinary norm at infinity.

## 1 · Input and conclusion

Take the finite Galois extension $L/K$, geometry $h$ on $L$, its restriction $H$, stabilizer $J$, rate $\lambda$ and place conventions of [localorbit](localorbit.md). Put $n_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$ and similarly $n_w$ for $L$. Write $A_K(X)=\sum_{u\mid\infty} n_u\log N_u(X)$, using either the absolute sum or Frobenius throughout. Let $\mu_v$ be a given Radon probability at every finite $v$ on the local prices dominated by $H+\lambda\log N_v$. Assume, for every nonzero integral placed array and every finite set $I$ of finite places,
$$
 \sum_{v\in I} n_v \int (H(X)-P(X))\,d\mu_v(P)\le\lambda A_K(X).
\tag{1}
$$
This formulation includes simultaneous control. A separate price chosen for each $X$ is not the stated law. If one starts only with the corresponding pointwise supremum comparison, the usual finite-dimensional separation argument gives such laws. Test a nonnegative integer combination of constraints on the product of those tensors, enlarge the finite prime lists to their union by nonnegativity, and use additivity at each fixed price. Pass to nonnegative real weights by homogeneity and continuity. Compactness of probabilities and separation as in [R2 §5.1][r5] give the result.

**Theorem.** There is a unique $J$-equivariant family $\nu_w$ of Radon probabilities on the dominated prices for $h$ over $L$ with
$$
 \boxed{\quad\mu_v=\sum_{w\mid v}\frac{n_w}{n_v}
         (\operatorname{res}_{w/v})_*\nu_w .\quad}
\tag{2}
$$
These laws satisfy (1) over $L$ for **all** its tensors, with $h,A_L$ in place of $H,A_K$. Equivariance means pushforward under (7) of [localorbit](localorbit.md). If $J$ acts transitively on the places over $v$, every individual restriction in (2) already has law $\mu_v$. If $J$ has more than one orbit there, the restrictions for different orbits are **mutually singular**. Thus a mixture in (2) can be essential, conditional on such a symmetry breaking by $h$. No example of a geometry exhibiting that breaking is claimed.

## 2 · Almost sure calibration

In (1) use a single $v$ and a fixed integral tensor at positions $ty$. Divide by $t$. The integrand divided by $t$ is nonnegative and tends to $H(X;y)-P^\infty(X;y)$ by [localorbit §3](localorbit.md). The right side after division tends to zero. Fatou's lemma gives equality of the limiting geometries almost surely. Use a countable list of integral tensors and rational placements, then the movement bound, grouping and scalar clearing. Thus $\mu_v$ gives full measure to prices calibrated at infinity for $H$.

All local price spaces used here are compact in pointwise topology. Indeed the scalar projection lower bound and domination give compact intervals on nonzero tensors, and the defining inequalities and equalities are closed. Rational placements suffice by the wire movement bound. For number fields the resulting spaces are metrizable and the calibration set is Borel by the countable tests above. This also distinguishes a full-measure statement from a claim about every point of the support.

## 3 · Lift first with unknown weights

At each $v$ take the disjoint union of the compact dominated spaces over $w\mid v$ with the place retained as a tag. Restriction to $K$ gives a continuous map $r_v$. By [localorbit §4](localorbit.md) its image contains the entire calibration set. Over that set each fiber is a **single finite $J$-orbit** of calibrated pairs.

There is a unique invariant probability $\eta_v$ on the union projecting to $\mu_v$. For existence, lift $\mu_v$ arbitrarily to the compact union, then average over $J$. To justify the first step, probabilities on the compact image are weak limits of finite atomic probabilities. Lift those atoms and take a cluster point. The image is closed and has full measure. For uniqueness, averaging any continuous test over $J$ makes it constant on each of the relevant fibers. Its maximum and minimum over a fiber are Borel on the compact image by upper and lower semicontinuity and agree almost surely. Thus its integral is determined. The images of distinct $J$-orbits of places are compact and disjoint on the full-measure calibration set, which proves the singularity assertion once the masses are positive.

We have yet to compute the masses of the place tags or establish (1) on new tensors.

## 4 · Transfer of the entire inequality

For a nonzero integral $L$-tensor $X$ put
$$
 X_0=\bigotimes_{\sigma\in J}\sigma X.
$$
It suffices first to prove
$$
 \sum_{v\in I} n_v \int (h(X_0)-Q(X_0))\,d\eta_v(w,Q)
 \le\lambda A_L(X_0).
\tag{3}
$$
Indeed $h(X_0)=|J|h(X)$, $A_L(X_0)=|J|A_L(X)$ by the permutation of the infinite places, and invariance gives the same factor for the integrals of the local prices. Here the absolute sum and Frobenius norm are both multiplicative.

Choose an integral $L$-tensor $C$ and $\gamma>0$ with
$$
 h(C)-h(\sigma C)\ge\gamma\quad(\sigma\notin J).
$$
This is [R2 Lemma 4.4][r4]. One can separate the distinct conjugate functions by a product as in [localorbit §2](localorbit.md), then take a maximizing conjugate and clear a denominator. For the empty condition take $C=1$. Write $C_R$ for the **same coefficients** at positions multiplied by $R\ge1$. Choose $c>0$ so large that for every $\sigma\notin J$ and every $w$ over $I$,
$$
 h(\sigma X_0)-\lambda\log N_w(X_0)<c\gamma.
\tag{4}
$$
These are finitely many finite numbers. The scalar projection bound gives $Q(X_0)\ge\lambda\log N_w(X_0)$.

Fix $R$, let $m$ increase and take $k=\lceil cm/R\rceil$. Use a nonzero $a_m\in O_L$ with
$$
 \log|a_m|_z\le m(A_L(X_0)-\log N_z(X_0))+O_L(1)
 \quad(z\mid\infty).
$$
The weighted sum of the exponents on the right before the constant is zero. Enlarge the radii by a common field constant in the convex body argument of [window §3](window.md). The scalar need not be a unit. Form the **single** nonzero integral $K$-tensor
$$
 U_m=\operatorname{Enc}(a_m X_0^m C_R^k)
$$
using (1) of [localorbit](localorbit.md) on the fixed union of the two sets of sites. The trace maps are free in the global geometry. Taking just the identity summand gives
$$
 H(U_m)\ge m h(X_0)+kR h(C).
$$
For each pair $(w,Q)$ over $v\in I$, write $P=r_v(w,Q)$. In the local upper bound of (2) of localorbit, each $\sigma\in J$ has $Q(\sigma X_0)=Q(X_0)$ by permutation of factors. Also $Q(\sigma C_R)\le R h(C)$ by integrality. Each $\sigma\notin J$ has $Q(\sigma C_R)\le R(h(C)-\gamma)$, so (4) pays for replacing $m h(\sigma X_0)$ by $mQ(X_0)$. All scalar shifts from $\sigma a_m$ are nonpositive. We obtain uniformly
$$
 P(U_m)\le m Q(X_0)+kR h(C)+O_R(1).
\tag{5}
$$
At an infinite embedding of $K$, expand the trace as a sum over the embeddings above it. The basis factors contribute a fixed norm and the number of summands is fixed. The choice of $a_m$ gives
$$
 A_K(U_m)\le m A_L(X_0)+k\max_{z\mid\infty}\log^+N_z(C)+O_R(1).
\tag{6}
$$
The middle coefficient is independent of the placement scale $R$. Apply (1) to $U_m$ with the original $\mu_v$, integrate (5) with the lifted $\eta_v$ and divide by $m$. Let $m\to\infty$ at fixed $R$, so $k/m\to c/R$, then $R\to\infty$. This proves (3). It also explains why the trace alone without a separating tensor need not control a specified local branch.

## 5 · Scalars force the weights

Write $b_w$ for the mass of tag $w$ in $\eta_v$. After removing the product over $J$, use the inequality just proved with $I=\{v\}$ and a scalar $x\ne0$ in the $l$th power of the prime ideal at $w$. Choose $x$ with
$$
 A_L(x)\le l\frac{\log|O_L/\mathfrak p_w|}{[L:\mathbb Q]}+O_L(1)
          =l n_w\frac{\log p}{e_w}+O_L(1)
$$
by the same lattice argument. All contributions are nonnegative, so
$$
 n_v b_w l\frac{\log p}{e_w}
 \le A_L(x).
$$
Letting $l$ increase gives $n_v b_w\le n_w$. These bounds sum to equality above $v$. Thus **every weight is forced**, $b_w=n_w/n_v$. Normalize the restriction to each tag to get $\nu_w$. Equation (2) follows, and (3) after removing $J$ gives (1) over $L$ on the whole preimage of $I$. Dropping any places gives every finite list by nonnegativity. The uniqueness already proved on the tagged union gives uniqueness of the equivariant family. Equivariance makes individual restrictions equal within each orbit of places.

If $J$ has more than one orbit above $v$, even the individual **pointwise suprema** on ground tensors from different orbits can be separated. Fix $w_0$ in one orbit and the separating $C$. Choose a calibrated $Q_0$ at $w_0$ by the result just proved. Take $R$ large so $Q_0(C_R)>R(h(C)-\gamma/3)$. Choose $a\in O_L$ of absolute value one at $w_0$ and small enough at all other places over $v$ to have $\lambda\log|a|\le -R\gamma$ there. Test $V_m=\operatorname{Enc}((a C_R)^m)$. The restriction of $Q_0$ has value at least $mQ_0(C_R)-O_R(1)$. For any $w$ outside the orbit and **any** dominated price there, every $\sigma\in J$ incurs the scalar loss, and every $\sigma\notin J$ incurs the geometric loss. Thus the price is at most $mR(h(C)-\gamma)+O_R(1)$. This gives strict separation at a single sufficiently large $m$. By reversing the orbits neither restricted supremum dominates the other. The full ground supremum is at least their maximum. Equality of that full supremum with the maximum over all restrictions would require checking (6) of [localorbit](localorbit.md) also for relevant uncalibrated prices or an independent approximation argument.

## 6 · What is preserved

The result keeps the rate, the chosen ground price law at every finite place, and the chosen geometric extension $h$. It provides the exact weights even with ramification. It allows arbitrary dependence of values within one local sample. No independence of different places enters. It uses no law at an infinite place. Further compatibility with those laws needs an additional argument. Passing to completions at finite places uses the density and continuity argument of [R2 §5.2][r5], and the restriction and mixture are unchanged.

[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md

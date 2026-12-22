# V88 · When can a given finite-place law be completed?

**Status.** Hand theorem for review. We use the local regularization, selection and completion results of [Rodgers R2 §§3–5][r3], which in turn build on [OpenAI's adelic comparison][adl]. The distinction here is that the finite-place probabilities are given in advance. [The rational argument](keptlaws.md) will prove the condition below using the original absolute-sum estimate.

## 1 · An exact condition on one field

Fix a homogeneous geometric log functional $h$ over a number field $K$. Use the conventions of [field laws](fieldlaws.md) and a **specified** family $\mu_v$ on the dominated prices at finite places at rate $\lambda>0$. For a nonzero integral placed array $T$ at positions $y$ put
$$
 d_{v,t}(P,T)=\frac{t h(T;y)-P(T;ty)}{\lambda},\qquad
 L_v(T)=\lim_{t\to\infty}\int d_{v,t}(P,T)\,d\mu_v(P).
\tag{1}
$$
The integrands are nonnegative and increasing for $t>0$. Indeed the convex function $P(T;ty)-th(T;y)$ is bounded above by the constant $\lambda\log N_v(T)$ and hence nonincreasing. Allow $+\infty$ in (1). Products give exact sums for $d$ and $L$. By the direct sum rule both vanish on shared unit labels, even on singleton supports. Translation invariance of each sample was noted in [localorbit §3](localorbit.md).

Write $T=T_0\otimes\prod_j D_{S_j}(l_j)$, where $D$ is a shared label of the indicated alphabet on the indicated nonempty set of sites. These are tensor products with independent labels, possibly at overlapping supports. Include the empty product. Set $\beta=\tfrac12\sum_j\log l_j$. Use the [residual](reverse.md) at each infinite $z$, with the **Frobenius** norm and subtractions over $K$, of lower $h$ by a strict positive gap per copy. The test is
$$
 \boxed{\quad \sum_{v\in I} n_v L_v(T)+\beta
       \le \sum_{z\mid\infty} n_z c_z(T).\quad}
\tag{2}
$$
Use all nonzero integral arrays with all such factorizations and all finite sets $I$ of finite places. It is enough to take $T_0$ integral. Scalar clearing together with the product formula gives the version with denominators if all denominator places are included.

**Theorem.** Condition (2) is necessary and sufficient for adding laws at the infinite places so as to obtain [R2 Definition 3.2][r3] on $K$, retaining $h$, $\lambda$ and **every $\mu_v$** on the coefficient field. At finite places the extension by continuity to the completion is understood. No uniqueness of archimedean completion is asserted.

## 2 · Two local points used in the proof

At a finite place the uniform operation bound of R2 Definition 3.2(iv) is automatic for our prices. A $K$-matrix $A$ between placed formats gives an array $C_A$ with its input and output indices at their designated sites. Supply the input by identity pairs at their own sites, each at global cost zero. If $A$ has uniform $h$-increase at most $a$ with arbitrary extra legs, then $h(C_A)\le a$. This includes the case of mixed operations acting on many sites. Thus
$$
 P(C_A)\le a+\lambda\log N_v(C_A)=a+\lambda\log\|A\|_v.
$$
Apply $A$ to any input by taking the product with $C_A$ and contracting matching indices at each input site. Those contractions have entries zero or one and finite-place norm at most one. This proves the claimed bound, including arbitrary extra legs. The zero matrix is automatic. This argument uses the maximum-entry operator norm and cannot be copied unaltered at infinity.

At an infinite place let $p_{z,s}$ be the power regularization of the soft sum decomposition of $h+s\log N_z$ at width $G+s$, where $G$ is half perimeter. [R2 Lemma 3.4][r3] gives
$$
 \frac{p_{z,s}(T)-h(T)}s\ge c_z(T),\qquad
 \lim_{s\downarrow0}\frac{p_{z,s}(T)-h(T)}s=c_z(T).
\tag{3}
$$
Any archimedean price of Definition 3.2 at rate $s$ is at most $p_{z,s}$ on $K$-arrays. Use the short decompositions of powers in that lemma. Folding a sum of $r$ terms costs $O(\log r)$ at fixed support, and here $\log r=o(m)$ for the $m$th power. This argument does not posit a sharp ordinary sum rule at the direct-sum width.

## 3 · Necessity

In the given full law apply the product inequality at positions $ty$ to $T_0$, dropping unused finite places by integrality. Reinsert the labels at the infinite places, where the direct-sum width is $tG+\lambda/2$. This gives
$$
 \sum_{v\in I} n_v \int d_{v,t}(P,T)\,d\mu_v(P)+\beta
 \le \sum_{z\mid\infty} n_z
       \frac{\mathbb E P_z(T;ty)-t h(T;y)}{\lambda}.
$$
For each infinite sample $t^{-1}P_z(\cdot;t y)$ is admissible at rate $\lambda/t$. In the operation hypothesis this uses homogeneity and the bijection on arbitrary extra positions. Apply the upper bound by $p_{z,\lambda/t}$ and then (3) as $t\to\infty$. This is (2).

## 4 · Sufficiency with the finite laws fixed

For every labelled input, (2), (3) and monotonicity of the finite losses imply
$$
 \sum_{z\mid\infty} n_z (p_{z,\lambda}(T)-h(T))
 \ge \lambda\beta+
 \sum_{v\in I}n_v \int (h(T)-P(T))\,d\mu_v(P).
\tag{4}
$$
Run the selection of [R2 Proposition 5.1][r5] on the infinite places **only**. On a fixed finite set of sites, take the compact spaces of additive minorants before imposing the direct sum as in that proof. By [R2 Lemmas 3.4 and 4.1][r4] the maximum at each single input is $p_{z,\lambda}$, with the operation bounds. For any nonnegative integer combination of desired inequalities, take the product of those tensors with these multiplicities, retaining all displayed labels. Enlarge the finite lists to their union by nonnegativity. The right side in (4) adds exactly on this product with the common list. Maximize the product once at each infinite place. This tests each nonnegative integer linear form on the slack set of the inequalities, and thus all nonnegative real linear forms by scaling and continuity. Separation gives probabilities satisfying any finite sublist simultaneously. Compactness gives all constraints.

Take a pure shared label alone. Its finite losses are zero, and each infinite upper increment is at most $\lambda\log l/2$. Their weighted sum is required to attain that bound. The direct sum prices of all labels therefore hold throughout the support by continuity. [R2 Lemma 4.2][r4] gives the direct-sum rule on every subset. The empty label list gives the product inequality on integral inputs for all finite lists, with a nonpositive tail for the increments of the finite prices. Clearing denominators and applying the product formula gives convergence and the result for all $K$-arrays.

Use [R2 Proposition 5.2][r5] for completion, arbitrary sites, stationarity and the complex analytic condition. In that proof the inequalities involving the finite places now have fixed right sides. They are unchanged under translation because each finite price is translation invariant. The bounds for union of site sets, the closed support constraints and the analytic argument at complex places are otherwise unchanged. At finite places extend by density using the ordinary sum inequality and the coordinate bounds as in R2 (5.3), keeping (iv) by continuity. These steps yield precisely the requested comparison. Compatibility across *different* number fields is addressed in [lawtower](lawtower.md).

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf

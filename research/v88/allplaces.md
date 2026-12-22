# V88 · Extending a complete comparison without reselecting any ground law

**Status.** Hand theorem for review. In contrast with the [finite-law completion problem](completion.md), the starting data here **include** a full comparison on one field. We use [localorbit](localorbit.md), [fieldlaws](fieldlaws.md), [complexlift](complexlift.md) and [archoperation](archoperation.md). This result does not need binary extraction, a change of archimedean norm, or a fresh selection of archimedean laws on the starting field.

## 1 · Statement

Fix a number field $K$, a positive rate $\lambda$ and a comparison over $K$ in the sense of [Rodgers R2 Definition 3.2][r3]. This includes a homogeneous geometry $H$ and a translation-invariant Radon probability $\mu_v$ on the allowed local prices at **every** place, with the expected product comparison and the uniform operation comparison of [OpenAI ADL Theorem A.1][adl]. Use the real-place convention of R2, taking real arrays on a real completion. Let $L/K$ be finite Galois, fix a homogeneous extension $h$ of $H$, and set $J=\{\sigma\in\operatorname{Gal}(L/K):h\circ\sigma=h\}$. Use normalized local degrees $n_v,n_w$ as in [field laws](fieldlaws.md).

**Theorem.** There is exactly one $J$-equivariant comparison at rate $\lambda$ with the given $h$ over $L$ whose local laws $\nu_w$ satisfy
$$
 \boxed{\quad\mu_v=\sum_{w\mid v}\frac{n_w}{n_v}
    (\operatorname{res}_{w/v})_*\nu_w \quad\text{for every }v.\quad}
\tag{1}
$$
This includes real and complex places. Uniqueness concerns the family of local distributions with this symmetry, not a joint coupling across places. It is conditional on the specified ground comparison and the extension $h$.

Moreover one may choose the entire system of [R2 Theorem 3.3(c)][r3] keeping the given ground laws and any fixed geometric extension to the algebraic closure, with equivariance under its stabilizer fixing $K$. With rate transport by R2 (3.2), these prescriptions and symmetry determine all the laws in that system.

## 2 · Almost sure recovery of the given geometry at every place

For nonzero $T$ over $K$ at positions $y$, define
$$
 D_{v,t}=tH(T;y)+\lambda\log N_v(T)-P(T;ty).
$$
Here $N_v$ is maximum entry norm at finite places and Frobenius at infinity. Each deficit is nonnegative. By the expected inequality at $ty$,
$$
 n_v\,\mathbb E D_{v,t}
 \le\lambda\sum_u n_u\log N_u(T)
$$
uniformly in $t$. The sum on the right is finite and independent of placement. Apply Markov's inequality at $t=j^2$ and sum over $j\ge1$. The first Borel–Cantelli lemma gives $D_{v,j^2}/j^2\to0$ almost surely. The movement rule bounds variation between consecutive squares by $O_{T,y}(j+1)$. Thus $P(T;ty)/t\to H(T;y)$ almost surely. Take a countable dense list of placements and all $K$-arrays, then use movement. This gives calibration on all ground arrays simultaneously. At infinity this step requires no convexity of $P$.

## 3 · One lift on the tagged union

For finite $v$, the product comparison on $K$ implies (1) of [field laws](fieldlaws.md) with the Frobenius bound. Apply the result there. Its restricted-coefficient prices extend uniquely to the completions by continuity, and they have the required uniform operation property by [completion §2](completion.md). Each finite sample is translation invariant.

At an infinite $v$ form the disjoint union over $w\mid v$ of the compact spaces of **individually compatible** prices for $h$. This uses the coordinate bounds, closed support conditions and continuity argument of [R2 §5.2][r5]. In particular the complex analytic rule follows from those closed algebraic bounds and the disk argument. Pointwise restriction to $K_v$ is continuous. It takes values in the admissible ground space. For operations this follows from [archoperation §3](archoperation.md), or R2 Lemma 5.3, and equality of the old operator norm after extension. The analytic condition at a complex place is independent of the conjugate realization of its coordinates.

By §2 and [archoperation §1](archoperation.md) almost every ground price has a nonempty restriction fiber which is a single $J$-orbit. Use the same compact probability argument as [field laws §3](fieldlaws.md). There is exactly one $J$-invariant law $\eta_v$ on this union restricting to $\mu_v$. At finite places let $\eta_v$ likewise denote the already constructed law with place tags. Write $b_w$ for the mass of a tag. We know $n_v b_w=n_w$ at finite places. Translations preserve the admissible spaces and commute with restriction and $J$. By uniqueness, translation invariance of the ground law gives translation invariance of every $\eta_v$, including at infinity.

## 4 · Transfer of the product estimate

We give the argument with **all** places in the estimate, before determining any of the infinite tag masses. Let $T\ne0$ be over $L$, and let $I$ be a finite list of places of $K$ including the infinite places and all places below the denominator places of $T$. Replace $T$ by
$$
 X=\bigotimes_{\sigma\in J}\sigma T .
$$
For each $v$, the quantity $\int(Q(X)-h(X))\,d\eta_v(w,Q)$ is exactly $|J|$ times the same expression for $T$ by invariance. Also $\sigma X$ is obtained from $X$ by local permutations for $\sigma\in J$.

Choose the integral selector $C$ of [field laws §4](fieldlaws.md) and a gap $\gamma>0$ on all conjugates outside $J$. Over the finitely many $w$ above $I$ the prices of $X$ have a uniform lower bound by coordinate projection. The prices of $\sigma X$ have a uniform upper bound by domination. Choose $c>0$ with $c\gamma$ larger than every such upper bound minus every such lower bound. Let $C_R$ be the same selector dilated by $R$, $k=\lceil cm/R\rceil$, and take
$$
 U_m=\operatorname{Enc}(X^m C_R^k)
$$
over $K$. This time no scalar balancing is needed. The coefficients are integral outside $I$ because the trace basis and $C$ are integral and $X$ is integral at every place above the complement.

At fixed $R$, the geometry gives $H(U_m)\ge m h(X)+kR h(C)$. For every tagged price $Q$ with restriction $P$ at $v\in I$, write $B_v=\lambda\max_{w\mid v,\sigma}\log^+N_w(\sigma C)$. Then
$$
 P(U_m)\le m Q(X)+kR h(C)+kB_v+O_{R,I}(1).
\tag{2}
$$
Indeed the tag formula costs at most fixed point operator shifts and a fixed soft sum of $|\Gamma|$ terms. For $\sigma\in J$ the first factor has the same price as $X$. For the other conjugates the loss of $kR\gamma$ on the selector pays for any increase. This proves (2) also at infinity where $B_v$ need not vanish.

Use the original product inequality on $U_m$. Outside $I$ all increments are nonpositive. Integrating (2) on the tagged spaces gives
$$
 0\le \sum_{v\in I} n_v\int (Q(X)-h(X))\,d\eta_v
       +\frac{k}{m}\sum_{v\in I}n_v B_v+O_{R,I}(1/m).
$$
First take $m\to\infty$ at fixed $R$, then $R\to\infty$. The second term disappears. Divide by $|J|$ to obtain the desired inequality on $T$ with the weights $n_v b_w$.

## 5 · The remaining weights and the tower

Take a nonzero scalar $a\in L$ and its inverse, including the places below all their zeros and poles. The last inequality in both directions gives equality in the scalar product formula with the weights $n_v b_w$. Subtract the ordinary product formula, using the previously proved finite weights. We get
$$
 \sum_{w\mid\infty} (n_{v(w)} b_w-n_w)\log|a|_w=0
 \qquad(a\in L^\times).
$$
Weak approximation at the infinite places forces every coefficient to vanish. For example approximate any tuple of positive real numbers by one element of $L$, taking one coordinate per conjugate pair. The limits of the log vectors fill the real vector space. Thus every tag has positive mass $n_w/n_v$. Normalize the conditional probabilities to get (1).

The product inequality now holds on the full preimage of $I$, and hence on arbitrary finite lists containing all infinite and denominator places by dropping nonpositive terms. Taking limits gives convergence by the same sign of the tail. All individual conditions hold on the support by construction, and the laws are stationary. Uniqueness follows from uniqueness on each tagged union.

For the simultaneous system, use any finite normal extension over $K$ containing the diagram, with the chosen global geometry. The preceding theorem gives the law there. Its restriction to a smaller normal field over $K$ is equivariant under the full stabilizer of the restricted geometry. Indeed any such automorphism extends to the larger normal field and the ordinary trace ambiguity over the smaller field corrects it to preserve the larger geometry, as in [lawtower §5](lawtower.md). Uniqueness gives consistency. For an arbitrary number field in the closure restrict by the local-degree mixture from a finite normal field over $K$ containing it. Any two choices lie in a larger one, and mixture coefficients compose by multiplication in towers. The operation bound descends by §3. These laws include real restrictions of complex laws by taking a larger field containing $\mathrm i$. Transport to all other rates by the spatial scaling in R2 (3.2). Conversely any equivariant system retaining the input has these same laws on the finite normal fields by the theorem, and hence on every subfield by the mixture. This proves the final assertion.

## 6 · Limits of the uniqueness claim

The theorem starts with the **entire** comparison on $K$. Starting with only finite-place marginals, [numberlaws](numberlaws.md) supplies at least one choice for the missing infinite places under the indicated assumptions and dependencies. Whether the finite marginals force a unique such choice on $K$ is a separate question. Equivariance concerns automorphisms preserving the chosen geometry. No stronger field symmetry of that geometry is assumed.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6

# V88 · Selecting a law at just one infinite place

[Statement](codeagreement.md) · [Mixed estimate](codeproduct.md) · [Checks](capchecks.md)

## 1 · Selection

Keep the notation of [codeproduct](codeproduct.md). We seek a law at $z$ having
$$
 \int P(T)\ge m_z(T),\qquad \int P(Y)\ge w(C)+\lambda\beta(C)
\tag{1}
$$
simultaneously for all nonzero $K$-arrays $T$ and all $K$-valued code tensors $Y$ carrying arbitrary roots of unity on the code. These are inequalities on means, with no possible conflict if $T$ is itself a code tensor. Both inequalities can be imposed.

Here are the steps in the selection, following [R2 §5][r5] but acting on just this one place. On a fixed finite set $S$, first take the compact space of product-additive minorants of $p_z$ in the proof of Proposition 5.1 there. Its defining conditions include the scalar rule, the ordinary sum bound at $G(S)+\lambda$, and the operation bounds uniform over arbitrary extra legs in the plane, tested here on $S$. Use the algebraic inputs over $K$ at this stage. Projection to a nonzero coordinate bounds every price below, and $d_z$ bounds it above. The rules are closed in these coordinate intervals. By [R2 Lemma 4.1][r4] the maximum at any one nonzero input is $p_z$ there.

For any finite list of (1) with nonnegative integer multiplicities, multiply the $T$'s into one tensor and the $Y$'s into one tensor, counting repetitions and using the scalar $1$ for an empty list. The code of the second product is the direct product with disjoint legs. Both $w$ and $\beta$ add, by projected cardinalities and total cardinality. The baseline $m_z$ adds by the old product rule. Apply [codeproduct (1)](codeproduct.md) to the resulting product and maximize there once. Its optimizer gives a nonnegative weighted sum of the slacks. Rational approximation and separation of the compact convex hull from the positive orthant therefore give a probability satisfying the finite list. Compactness gives all of (1) on $S$.

On every nonempty subset of $S$ a shared label is among the unsigned codes. Its demanded lower bound is the individual upper bound. The continuous slack therefore vanishes throughout the support. [R2 Lemma 4.2][r4] restores every direct sum on its own support, at $G+\lambda/2$. This step uses the shared labels alone.

## 2 · Extension and stationarity

Use the compact extension and analytic argument of [R2 Proposition 5.2][r5] and [ADL §§A8–A9][adl]. Briefly, prices on $K$ extend by density using the ordinary sum bound and coefficient norm control on each fixed format. Operation bounds on $K$ pass to local inputs with the specified operations. The complex analytic property uses the disk argument of those sources. The integral inequalities on $K$ are pointwise closed conditions on the measure. Finite lists of sites and constraints fit in their union, so one obtains a measure for all sites. Both right sides of (1) are unchanged by translating every site, by stationarity of the old law and translation invariance of $w(C)$. Averaging over translations as in those sources preserves them. This is the only symmetry of the old archimedean law used here. We have not assumed each sample to be translation invariant.

The first inequality passes to all nonzero local inputs by density and the coordinate bounds, uniformly on a small neighborhood with a fixed nonvanishing entry. The global product comparison still holds, since only one expected term has changed, and it has increased or stayed equal. Convergence of its sum is unaffected. All the previous operation bounds required by the same $h$ have been retained. Repeating this construction at the finitely many infinite places gives the simultaneous conclusion.

The [order result](order.md) further gives dominance on every increasing convex test of any finite vector of local log prices. The conclusion concerns distributions. It does not construct a coupling in which each individual price increases on every tensor.

## 3 · What holds pointwise

When $h(Y)=w(C)$, in particular on every unsigned code, $P(Y)\le w(C)+\lambda\beta(C)$ by the individual upper bound. Its continuous nonnegative slack has zero integral by (1). Thus equality holds on the entire support for each such $Y$, and therefore simultaneously there for the whole family. This argument uses no countability assumption on positions. If originally a sample on the support missed this upper bound, the old expectation would be strictly lower. This proves the maximality assertion in [codeagreement](codeagreement.md).

For arbitrary phases $h(Y)$ can be larger. For example, four signs on the full two-bit support can form the nonsingular matrix with rows $(1,1)$ and $(1,-1)$. At positive distance its ordinary value is strictly positive although $w(C)=0$. An expected lower bound together with this larger upper bound does not force the same pointwise conclusion.

## 4 · Arbitrary complex phases in expectation

Here is a further consequence using [extension of a full comparison](allplaces.md), including its uniqueness with equivariance. A law can be chosen maximal at $z$ above the given one, with all other places fixed. Indeed the constraints on the means at fixed $h$ and the remaining places give a compact family, as in [expose §4](expose.md), and increasing chains have upper bounds by compactness. Equivalently maximize a strictly positive weighted sum on a countable dense list of inputs and positions after bounding each summand separately. Continuity and movement give maximality for all tests. By (1) this choice attains the stated conclusions. We claim that if $K_z=\mathbb C$, for this maximal choice the second inequality in (1) holds even for **any complex coefficients of modulus one on the code**.

To justify the extra phases, take a finite Galois $L/K$, a homogeneous extension $h'$ and the equivariant extension of the comparison. The extension is maximal at each $w$ above $z$ with all its other places fixed. Indeed suppose one could improve at $w$. Average the changed family over the stabilizer of $h'$ in $\operatorname{Gal}(L/K)$. The average dominates the old means everywhere, with strict improvement on at least one test if there was any before averaging. Here the original extension was equivariant and the identity contributes with positive weight. No place outside the set over $z$ changes. Restrict by the local-degree mixture. By [allplaces](allplaces.md) this is a comparison over $K$, and it dominates at $z$. Maximality on $K$ forces equality of the means on every test there. Equality of means on all tensors implies equality of the law by [order §2](order.md) or by taking exponentials via direct sums and recovering mixed moments. Uniqueness of the equivariant extension now forces equality upstairs, contradicting strict improvement.

In particular take $L$ containing all roots of unity of a given order. At each $w$ over $z$, (1) holds for every assignment of these roots. Via each extension of the chosen embedding the whole finite set of roots is available, so the mixture on $K_z$ inherits the bound for every such assignment. Increase the orders and use density on the unit circle, continuity and the fixed nonzero coordinate. At a real place the analogous real signs are already covered by (1), without any extension.

This last argument uses the full field-extension result. The basic improvement and equality on unsigned codes in §§1–3 are independent of it.

[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=24

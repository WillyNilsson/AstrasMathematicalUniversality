# V88 · How mixing can be undone at a common geometry and rate

[Cycle criterion](cycle.md) · [Local approximation](cyclelaw.md) · [Integer separation](cycleproof.md)

**Hand argument.** Global convexity would be a strong and generally inappropriate hypothesis when the geometry is part of the choice. Here the local evaluations themselves reveal the geometric parameter. We only require convexity of the available tuples of laws **with the same geometry and rate**.

## 1 · An arithmetic bound that distinguishes the parameters

Let $q=P/\lambda_C$, let $\nu_{C,v}$ be its law and put $b_C=H_C/\lambda_C$ on ground-field inputs. The compact parameter space $\mathcal B$ is the union of the images of the families in the product of geometric coordinate intervals. On a binary wire of length one, $H_C=\log2$. Consequently $b_C$ determines both $H_C$ and the positive rate. We require compact families with continuous parameter and divided-law maps, rates in a compact subset of $(0,\infty)$ and, for every observed $v$ and integral $T\ne0$ at positions $y$,
$$
  \sup_C \int\left|q(T;ty)/t-b_C(T;y)\right|\,d\nu_{C,v}
       \le D_{v,T,y}/t \qquad(t\in\mathbb N_{>0}).
\tag{70}
$$
This is a bound for one coordinate at a time. Even uniform convergence to zero without a rate suffices.

Here are two sufficient conditions, with $y$ arbitrary.

* For finite data the expected absolute-sum or Frobenius estimate on every integral array, in the normalization of [field laws (1)](fieldlaws.md), gives (70). At $ty$ the finite deficit is nonnegative, by integrality and individual domination. Its expectation times $n_v$ is bounded by the budget divided by the rate after using $q$. The budget in these units does not depend on $t$. This works for unpinned additive laws when that estimate has been imposed.
* For full comparisons use [the bound on all deficits](allplaces.md). At each place the expectation of the nonnegative $t b_C(T;y)+\log N_v(T)-q(T;ty)$ is at most $h_2(T)/n_v$. Thus $D_{v,T,y}=h_2(T)/n_v+|\log N_v(T)|$ suffices. Here the finite norm is the maximum-entry norm and the infinite norm is Frobenius. The proof uses the product comparison on the ground field. It needs no almost-sure claim about every point of a support.

At fixed common parameters this entire step is unnecessary. Without a local link such as (70), different global data could in principle be attached to exactly the same observed local laws.

## 2 · Equality of mixed profiles retains local data with the parameter

For each family $\mathcal C_i$ choose a Radon probability $\eta_i$ on its members whose barycenter of profiles is the given common point of the closed convex hulls. Such a probability exists because probabilities on a compact Hausdorff space are compact in the weak topology, finite mixtures are dense, and each profile coordinate is continuous. For each place the mixtures of the divided local laws have the same means of all evaluations. Define the mixture by its integrals of continuous functions, using the Riesz representation theorem. By [the local approximation lemma](cyclelaw.md), the mixed probability on divided local functions is identical across the families.

More is true. Let $S_v$ be the compact set of divided local functions, or a common compact closure as in the lemma. For every $F\in C(S_v,\mathbb R)$ and $f\in C(\mathcal B,\mathbb R)$, the numbers
$$
      \int f(b_C)\left(\int F(q)\,d\nu_{C,v}(q)\right)d\eta_i(C)
\tag{71}
$$
are independent of $i$. To prove it, first take $f$ polynomial in finitely many coordinates of $b$. Inside the inner integral replace those coordinates by $q(T;ty)/t$. The new integrand is a continuous function of $q$ alone. The replacement error tends to zero uniformly in $C$ by (70) and the boundedness of $F$. For the polynomial step all scaled inputs lie in a fixed box by the upper bounds, homogeneity and scalar projection. A polynomial is Lipschitz on this box. The algebra of finite-coordinate polynomials contains constants and separates $\mathcal B$, so ordinary Stone–Weierstrass gives (71).

Taking $F=1$ gives one common parameter distribution $\rho$ on $\mathcal B$. This use of local data is why arbitrary mixing of unrelated global geometries does not supply a spurious common choice here.

## 3 · Returning to an actual fiber

Choose any $b$ in the support of $\rho$. For each open neighborhood $V$ of $b$ take $0\le f_V\le1$ continuous with $f_V(b)=1$ and support inside $V$, by compact Hausdorff regularity and Urysohn's lemma. Replace every $\eta_i$ by the probability with density
$$
        \frac{f_V(b_C)}{\int f_V\,d\rho}.
$$
The denominator is positive and the same for every family. The new barycenters of the divided laws still agree at every observed place by (71). As $V$ shrinks, take a joint convergent subnet of this finite list of probabilities. Each limit has parameter distribution $\delta_b$, hence is concentrated on the corresponding closed fiber. Continuity of the expected observations preserves equality of the barycenters.

The image of the fiber in tuples of divided laws is compact convex by hypothesis, so the common barycenter belongs to each fiber image. At a fixed $b$ the rate and geometry are fixed, and multiplying each divided price by that rate returns its original law. Thus there is one actual common tuple at that geometry and rate. In fact the argument works over every parameter in the support of the common mixture. It does not choose a coupling of samples between different places.

The proof also explains a one-place exception to the convexity requirement. If the sole observed local law in each choice is a point mass, then a common mixture supported on each compact set of allowed points yields a common point. Use the same restriction to a parameter fiber first when necessary. With several places, restrictions on which deterministic choices may be used together can defeat this implication. See [the explicit two-place example](cycleexamples.md).

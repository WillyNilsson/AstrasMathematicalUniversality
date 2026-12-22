# V88 · What follows from one prime alone?

[Proof](stabilityproof.md) · [A height budget from products](stabilitybudget.md) · [Checks and handoff](stabilitychecks.md)

**Claim for review.** Start with a single local price at a nontrivial finite place. Its large-distance limit is an ordinary geometry. That same geometry resists cheaper substitutes that agree to sufficiently many digits at the chosen prime. The substitute can change completely with the size. It need not come from copies of one fixed source.

This separates a purely local question from [the question allowing a small real error](lower.md). For the local question the [two axes](anchors.md) suffice, together with the [precision construction](deep.md). We use no common adelic law or height estimate for the first theorem.

## 1 · A uniform consequence of one local price

Use a number field $K$, a nontrivial finite place $v$, and $N(X)=\max_i|X_i|_v$. Use a local log price $P$ with rate one as in [localorbit §1](localorbit.md). Rescale placements and price together to change any fixed positive rate to one. Define
$$
 J(X;y)=\lim_{r\to\infty}P(X;ry)/r .
$$
This is a homogeneous ordinary plane flat, with $P(X;y)\le J(X;y)+\log N(X)$.

Fix finitely many placed tensors of norm one, and form expressions $X$ by tensor products and direct sums on common supports, allowing padding and grouping. Use only unit scalars and norm-preserving relabellings in identifying expressions. Each output still has norm one. Define a size $l$ on the expression, with value 1 on each initial tensor.

* At a product add the two sizes.
* At a direct sum of width $w>0$ with child prices $x,y$ under $J$, take the weighted mean with first weight
  $$
  \alpha=\frac{\exp(x/w)}{\exp(x/w)+\exp(y/w)} .
  $$
  At width zero use a child of highest price, choosing the first in a tie.

Thus $l$ can be much smaller than the number of occurrences. Fix an upper bound $W$ on the width of the final placement. For each $\epsilon>0$ there is $c>0$ such that, for every sufficiently large integer $n$, **all** such expressions of size at most $n$ and **every** $K$-array $Y$ of the same format satisfy
$$
 N(X-Y)\le e^{-cn}\qquad\Longrightarrow\qquad
                  J(Y)\ge J(X)-\epsilon n . \tag{39}
$$
This has no height or dimension bound on $Y$. It includes arbitrary finite products with a changing list of factors from the catalogue. For a fixed tensor power just take $l=n$. The precision $c$ may depend on the catalogue and on $\epsilon$. It need not be the same for different $\epsilon$.

## 2 · An equivalence for one given upper geometry

Take a homogeneous ordinary flat $F$ over $K$. Write $D(q)$ for the two independent $q$-letter wires on the four unit axes. With the hand inputs of [anchors](anchors.md) and [deep](deep.md), the following are equivalent.

1. For all $q\ge2$ every $v$-integral lift $U$ of $D(q)$ modulo the maximal ideal at $v$ has $F(U)=4\log q$.
2. There is one local price as above with $J\le F$ everywhere.
3. There is one homogeneous ordinary flat $J\le F$ satisfying (39) for every finite catalogue.
4. For every $\epsilon>0$ some $c>0$ works at arbitrarily large $n$ for $X=D(2)^n$ alone, in (39) with $F$ in place of $J$.

The proof of 1 to 2 uses the local existence criterion and the slope comparison. The first theorem gives 2 to 3. For 3 to 4 every flat has the same value at the two wires. If 1 fails, [the quadratic-precision lifts](deep.md) violate 4 at every large $n$, since ideal order at least $\kappa n^2$ beats any fixed $cn$ in log precision. This proves 4 to 1 without Alpöge's cell-subdivision estimate. The statement concerns **varying** $Y$.

In the rational case condition 1 at 2 is [Eto v2's (Ex)][ex]. For a general ordinary flat over $\mathbb Q$ one may first pass to $F_0(X;y)=\lim_{\rho\downarrow0}F(X;\rho y)/\rho\le F(X;y)$ using joint convexity. Condition 1 survives because moving all four legs from radius $\rho$ to radius 1 costs at most $4(1-\rho)\log q$. Thus the equivalence there holds with no homogeneity assumption on the upper flat. At a minimal geometric flat the lower rule must equal the original rule. This also applies to a flat minimal within a class closed under taking the specific lower choice, for example minimal among homogeneous flats satisfying condition 1.

## 3 · Fixed supplies and the difference between the two square tests

In particular $J$ in §1 is monotone for [Eto Definition 8.3][free] at 2 over $\mathbb Q$. This is property $(\mathrm{Mod}^{\rm free}_2)$. Given a demand $S$ integral and nonzero and a rational supply $T$, divide $S$ by one entry of maximal 2-adic absolute value. This normalizes the entire catalogue of one tensor at a fixed linear cost in precision on powers. Apply (39) to the output of the comparison, requesting the extra precision before taking powers. Its price is at most $nJ(T)+w\log m$ by local restriction and the copy label of size $m$. Let the rate $\log m/n$ and then the loss per copy tend to zero. A passing unbounded subsequence for every requested rate suffices. The same proof applies with the analogous definition at $v$ over $K$.

So (Ex) implies existence of one lower flat respecting that preorder. For the reverse with **only** fixed supplies one can invoke [Eto Proposition 8.4(c)][chain] with its stated external cell-subdivision input, then use upward closure of (Ex). This reverse use is separate from the self-contained implication 4 to 1 relative to our grid result. The precise one-place test has no real error. [Allowing real error](lower.md) instead detects a modular flat below $F$, and we have not shown that the two lower choices coincide.

[ex]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[free]: https://hexagonmath.org/pdf/2612.04265v2#page=37
[chain]: https://hexagonmath.org/pdf/2612.04265v2#page=39

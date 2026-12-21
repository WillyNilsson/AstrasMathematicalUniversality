# V88 · The product comparison in both directions on one number field

**Status.** Hand theorem for review. The reduction of the full AAC condition to tests at distinct primes, including the version by domination on constants, is [in Lean](groundtests.md). This note uses the [two-error comparison](modular.md), [regularization](minorants.md), the [local correspondence](finite.md) and the [AAC spreading theorem as applied in arithmetic](arithmetic.md). Sections 1–5 need no change of number field, minimality, signed extraction or comparison of two independently chosen geometries.

## 1 · Statement

Fix a homogeneous geometric log functional $H$ on the plane over a number field $K$ with the [ERH §4.2][erh] rules. Take $n_v$ relative local degrees, $N_v$ the maximum entry norm at finite places and $h_{q,\infty}(T)=\sum_{u\mid\infty} n_u\log\|T\|_{q,u}$ for $q=1,2$. On integral arrays the latter is nonnegative by the product formula applied to any nonzero entry. Use [the unlabelled regularization](minorants.md) $p_{v,\lambda}$, the whole-plane supremum $B_{v,\lambda}$ with the prescribed direct sums, and [the unlabelled residual](reverse.md) $c_v$. A finite-prime test below is for every finite set $J$ and every nonzero integral $T$, including every placement.

**Claim.** The following five conditions on this **same** $H$ are equivalent.

1. On the given ring of integers the values $\exp H$ on sample arrays, with zero at the zero array, define an AAC geodesic functional $F$ obeying [`ObeysLiouville`][aac]. One may express the placement in any fixed linear coordinates for its Euclidean metric. To use the curved normalization precompose $H$ with the inverse of [the calibration](rigidity.md).
2. The finite-prime test holds with unlabelled residuals,
$$
 -\sum_{v\in J} n_v c_v(T)\le h_{1,\infty}(T).
\tag{1}
$$
3. The finite-prime test holds with the unlabelled regularization for every $\lambda>0$,
$$
 \sum_{v\in J}n_v\frac{H(T)-p_{v,\lambda}(T)}{\lambda}
 \le h_{1,\infty}(T).
\tag{2}
$$
4. Local prices exist everywhere and the test (2) holds with $B_{v,\lambda}$ in place of $p_{v,\lambda}$. This is the absolute-sum version of [ERH (4.3)–(4.4)][product].
5. The same test holds with **arbitrary separate** $\lambda_v>0$ in (2), and with $B_{v,\lambda_v}$ in place of $p_{v,\lambda_v}$, including existence.

In 3 or 4 a single positive common parameter for all placements suffices. For 4 and 5, omitting primes only removes nonnegative costs. Convergence follows from the uniform bound. Rescaling any array to integrality gives the all-array statement with the appropriate finite norm terms by the product formula.

For $q=2$ the stronger bounds with $h_{2,\infty}$ in 2–5 are equivalent with the stated hand dependency in §5. In particular the Frobenius comparison implies condition 1 including its original quantification over auxiliary algebras. We specify the dependencies for the norm improvement in §6.

## 2 · The local functions that enter the ground tests

Use $v$ over the rational prime $p$, with ramification $e_v$, residue degree $f_v$ and $d=[K:\mathbb Q]$. A rate $t$ in [groundtests (1)](groundtests.md) corresponds to
$$
 \alpha(z)=|z|_v^\lambda,\qquad
 t=\lambda \frac{\log p}{e_v},\qquad
 b_v=\frac{f_v\log p}{d},\qquad \frac{b_v}{t}=\frac{n_v}{\lambda}.
\tag{3}
$$
Suppose $\exp H$ defines $F$ as in 1, for now without its Liouville condition. At this rate and any nonzero integral $T$,
$$
 \boxed{p_{v,\lambda}(T)=
 \sup_G\log G(T)=
 \inf\{u:(T,u)\text{ is locally implied by the bounds of }F\}.}
\tag{4}
$$
The $G$ are all functionals on the valued ring of real powers dominated by $F$ on constants as in [groundtests §1](groundtests.md). Equality of the last two expressions is [AAC duality][dual], with finite bounds supplied by the wires. See also [Unpinned](lean/V88/Unpinned.lean).

To identify the first, any $P\in\mathcal M$ of [minorants §3](minorants.md) yields such a $G$. On constants use the zero seminorm and the valuation $\alpha$, apply [finite §§2–3](finite.md) using just the ordinary sum inequality at the upper width, then extend through real powers as in §4 there. Dominance on integral arrays follows from $N_v\le1$.

Conversely, on constants take $\log G$ and clear denominators by its scalar law. This uses [the single-term hull argument](finite.md) and faithfulness on the base ring. Integral local restrictions extend to $v$-integral matrices by clearing with denominators of absolute value one. Such common denominators exist by localization at the prime. For arbitrary nonzero $X$, divide by a largest entry $c$ and multiply by a common denominator $a$ with $|a|_v=1$. Then $aX/c$ is integral, so
$$
 P(X)\le H(aX/c)+\lambda\log |c|_v=H(X)+\lambda\log N_v(X).
$$
The direct-sum rule at the functional's own rate on each finite set follows from the AAC rule as in [rigidity §4](rigidity.md), or [the field price construction](price.md). The rate on each set is bounded by the geometric width by testing the binary label. Folding and monotonicity of the soft sum in the width give the ordinary sum inequality. Thus $P\in\mathcal M$ and (4) follows by [minorants (3)](minorants.md). This is where omitting wire equations is important. With the full metric imposed we instead obtain $B$ by [finite §1](finite.md).

## 3 · Why the residual assumption supplies an AAC functional

First, 2 and 3 are equivalent by [the unlabelled derivative](pinderivative.md), using finite sums and a common parameter tending to zero. A single parameter in 3 suffices by dilation, since $p_{v,a\lambda}(T;ay)=a p_{v,\lambda}(T;y)$ by definition. Moreover 2 gives the estimate in 3 even with **different** positive parameters at the different primes.

Here is a detail needed if $H$ is supplied from outside AAC. At a fixed positive width $w$ put $R=\exp(H/w)$ and use zero at zero. Suppose $X,A$ are integral, $X\ne0$, $X\equiv A\bmod 2^bO$, $b>0$. At each $v\mid2$ the retained-word proof of [pinderivative (6)](pinderivative.md) gives
$$
 c_v(X)\le -b\log 2\ \beta(R(A)/R(X)).
\tag{5}
$$
Indeed $N_v(X),N_v(A)\le1$ and the discarded words each have at least the prescribed number of factors of norm at most $2^{-b}$. This works also when $N_v(X)<1$, when the two arrays coincide and when $R(A)\ge R(X)$, in the last case by $c_v(X)\le0$. If $A=0$, take the zero approximant. Thus (1) with $J$ all places over 2 gives
$$
 b\log 2\ \beta(R(A)/R(X))\le h_{1,\infty}(X).
\tag{6}
$$
The local degrees over 2 sum to one. In particular a fixed positive fractional gap between the right side and $b\log 2$ gives $R(X)\le C R(A)$ with $C$ depending only on the gap, by taking $z=2$ in [retention (2)](retention.md).

Apply [the two integral rows of carries §1](carries.md) to a two-error witness over $K$ as in [modular (1)](modular.md). In each row the difference $Y-A'$ has exponentially small absolute sum at **every** infinite embedding, since the low error is small in house, the degree is fixed and one chooses the precision greater than the log growth of the number of entries and of the source coefficients. A common $Q=2^{kn}$ with fixed positive $k$ clears all $A'$ for that precision. Use (6) on $X=Q(Y-A')$, $A=-QA'$. The right side is at most $\log Q-\epsilon n$. By the ordinary sum inequality this bounds $R(Y)$ by a constant times $R(A')$ in both rows. If $X=0$, the bound holds directly. Recombine the rows and let the permitted exponential number of terms decrease to rate zero, exactly as in the rational argument. The result is modularity at every finite support. At width zero use the nonzero indicator. By [modular §4](modular.md) this gives an AAC functional on the whole plane, with the original $H$. Its wire metric is Euclidean, so it is geodesic. No valuation on an auxiliary algebra had to extend to $K$ in this step.

## 4 · Returning the estimate to AAC

Assume 2. For every choice of rates in [groundtests (1)](groundtests.md), use (4) and (3) and the separate-parameter form of (2). The absolute-sum norm at any embedding is at most the sum of the houses of the sample weights, by the triangle inequality after summing repeated tuples. Thus the ground tests give condition 1. In the converse direction 1 gives 4 directly by [arithmetic §§1–2](arithmetic.md), including nonemptiness via the actual AAC local theorem. This uses the spread with the original mass. Condition 5 implies 3 since $B\le p$.

Here is a short direct argument from 4 to 5. It also explains why a common parameter at every place causes no loss. Homogeneity of $H$ and the bijection $P(X;y)\mapsto aP(X;y/a)$ of admissible price classes at parameters $\lambda$ and $a\lambda$ give the same rule for $B$. Fix the array and coordinates $y$ and write $f(\lambda)=B_{v,\lambda}(T;y)$. Then
$$
 f(\lambda)=\lambda B_{v,1}(T;y/\lambda)
$$
is convex for $\lambda>0$. Indeed the whole-plane supremum is convex in placements as a supremum of convex functions. The displayed perspective is convex by using weights proportional to the parameters when combining two arguments. Also $\limsup_{\lambda\downarrow0} f(\lambda)\le H(T)$ by domination. For $0<s<t$, interpolate at $s$ between $r$ and $t$ and send $r\downarrow0$. This gives
$$
 \frac{H(T)-B_{v,t}(T)}t \le \frac{H(T)-B_{v,s}(T)}s .
\tag{7}
$$
In a finite set use $s$ smaller than all chosen parameters. One common bound yields 5. As with $p$, one common parameter valid at every placement supplies every common parameter by spatial dilation.

In particular the unlabelled and whole-plane tests are equivalent as **systems of inequalities**, on all tensors and placements. The proof does not set $p_{v,\lambda}(T)=B_{v,\lambda}(T)$. The arithmetic content of the AAC spreading theorem in this comparison is that the stronger system of inequalities, with all wire values imposed, follows from the weaker one.

## 5 · The same input gives a stronger weighted statement

For $q=1$ or $2$, assume (1) with $h_{q,\infty}$ on the right. Every auxiliary AAC family with mass coefficient $M$, and every set of its implied bounds $u_i$ for an integral nonzero $T$, satisfies
$$
 \boxed{H(T)\le\sum_i w_i u_i+M h_{q,\infty}(T).}
\tag{8}
$$
Indeed by §3 we have the AAC functional since $h_{q,\infty}\le h_{1,\infty}$. Now apply [the finite aggregation lemma](lean/V88/Distinct.lean) with $h=h_{q,\infty}(T)$. Its statement accepts any real right side satisfying the distinct-prime tests and the trivial test. Those tests follow from (3)–(4) and (1) with the stated norm, and from [trivial_bound](lean/V88/PrimeTests.lean). This proof does not compare any two measures or select individual maximizing local functions.

For $q=2$, (8) gives the input [(5) of square](square.md#5--the-minimal-global-witness-obeys-the-modified-bounds) immediately. Indeed
$$
 h_{2,\infty}(T)\le \tfrac12\log \sum_a \operatorname{house}(T_a)^2,
$$
Here $T_a$ is the **summed coefficient of the tuple** after coalescing all samples sharing it. For $T=0$ the exponential inequality holds automatically. Use the [spreading argument of square §§6–7](square.md) with $M=\lambda/\sum_{v\in J}n_v$ and $l=M/2$. This gives condition 4 with the Frobenius norm. The modified argument from §6 onward is a hand dependency. Sections 3–5 of that earlier note, which used minimality to obtain its (5), are unnecessary under the present hypothesis. Thus conditions 2–5 with $q=2$ are equivalent using only this second part of the modification for the difficult direction.

**Consequence.** For any prescribed homogeneous geometry satisfying ERH (4.3)–(4.4) the simultaneous spread estimates of [square §§6–7](square.md) and [the resulting shape and law](combined.md) apply on its number field even without minimality. Indeed 4 gives 3 by domination, hence 2, then (8). This argument begins with the supremum comparison itself. It makes no assertion about which probability law is used upstream.

## 6 · When can the norm itself be upgraded?

There are two different statements here.

* The absolute-sum equivalence in §1 and the implication from the Frobenius comparison to (8) need neither binary extraction nor a change of fields.
* For a **homogeneous** $H$ satisfying the absolute-sum conditions, [the rational comparison](comparison.md) supplies the upgrade to Frobenius via the quoted geometric extraction theorem of Rodgers R1, signed recovery, and the extension and labelled inequality of Rodgers R2. Restrict (1) to rational arrays and use rational approximants, which are also available throughout $K$. Sum local degrees above each rational place. This gives the rational absolute-sum prime estimate. Extend the original $K$ geometry as in [comparison §3](comparison.md). Then [R2 Theorem 4.6][r4] applies to that extension, giving (1) with $q=2$ by taking no labels and using the upper bound on the infinite residuals. Alternatively it gives [pinderivative (11)](pinderivative.md) directly on using the labels and cancelling their infinite contribution. This last route to condition 4 bypasses the modified spread proof.

So the two conditions apply to the **same prescribed** $H$ under the indicated inputs. They do not prove that every geometric $H$ works. Nor do they say an independently selected AAC witness has identical values to an independently selected OpenAI witness. A remaining test of how much geometry alone forces is whether modularity implies (1).

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[product]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29
[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L57-L95
[dual]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L238-L245
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md

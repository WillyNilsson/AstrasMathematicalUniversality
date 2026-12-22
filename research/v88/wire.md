# V88 · When nearly correct crossing tests force an exact choice

[Geometric proof](wireproof.md) · [Consequence for reduction modulo a prime](wirelift.md) · [Checks and handoff](wirechecks.md)

A functional can price two very long crossing lines almost perfectly and still have the wrong value at the centre. The useful freedom is to **move the entire experiment together**. There is a quantitative result under very weak assumptions on the distance. For a compact family of arithmetic choices it gives a way to select one that satisfies all the geometric requirements at once.

## 1 · What is actually equivalent

Fix a number field, one homogeneous geometric log functional $H$ and a positive rate $\lambda$. At each of a nonempty collection of nontrivial finite places use a probability law on the whole plane of [additive minorants](minorants.md) at this rate. Point masses are allowed. The prices obey the ground bounds, with no prescribed equality on shared labels. Let $C$ be a nonempty compact family of these tuples for the product of weak topologies. Extra compact data may be kept.

Assume $C$ is invariant under **common translations** of the placements. This acts by precomposition on prices and pushforward on laws. Other data may move with the translation provided membership in $C$ is preserved. No averaging of choices or convexity of $C$ is required.

Write $W_{R,i}$ for the binary equality tensor between $-Re_i$ and $Re_i$ on axis $i$, and $Z_R=W_{R,1}W_{R,2}$ for their product with independent indices. For finite nonempty $I$ and fixed positive weights $\omega_v$ set
$$
 L_I(\mu,R)=
 \sum_{v\in I}\omega_v
 \left(4R-\int P(Z_R)\,d\mu_v(P)/\log 2\right).
$$
All summands are nonnegative. Then the following statements are equivalent.

* A **single** tuple in $C$ has at every place a law supported on normalized local prices, with the direct sums on all finite subsets of the plane required by [ERH §4.2][erh].
* For every finite nonempty $I$,
$$
 \boxed{\liminf_{R\to\infty}
    \frac{\min_{\mu\in C}L_I(\mu,R)}{R}=0.}
\tag{70}
$$

The minimizers, sequences of radii and rates of convergence may depend on $I$. One can restrict to integer radii. One can even require the second statement only along a cofinal collection of finite sets, using the same weights. The geometric result behind this equivalence is [in Lean](lean/V88/WireCompact.lean). The arithmetic interpretation uses the hand arguments in [minorants](minorants.md) and [anchors](anchors.md).

## 2 · The size of an obstruction

Suppose that at a single radius $r>0$ the minimum in the numerator on a finite $I$ is $E>0$. Put $s=\sum_{v\in I}\omega_v$. Then at **every** $R>0$,
$$
 \min_{\mu\in C} L_I(\mu,R)
 \ \ge\ R\,G_s(E/r)-E,\qquad
 G_s(x)=\frac{2s}{3}\left(\sqrt{1+\frac{3x}{2s}}-1\right)^2 .
\tag{71}
$$
This is a sufficient bound. There is no claim of optimality over possible metrics. In particular a persistent shortfall cannot be hidden in a vanishing fraction of both long lines.

A consequence concerns a single nontrivial finite place. If one congruent lift of two crossing wires has too small a geometric value, the unnormalized AAC ground bound already misses a fixed amount **uniformly over every positive rate**, even rates tending to zero. See [the bound in both directions](wirelift.md). This is an obstruction theorem, with the existence of a bad lift still open in the case of interest.

## 3 · Why the common translation matters

For a metric-level control let $f(t)=\operatorname{sign}(t)(|t|-1)_+$, and take the distance of the images of two plane points under $(x,y)\mapsto(f(x),f(y))$ in the Euclidean metric. This pseudometric is bounded by the Euclidean one. Both unit wires at the origin have distance zero. Their total length deficit stays equal to four at every radius $R\ge1$. The relative deficit tends to zero, yet the original pseudometric never becomes exact. Translating both coordinates far to the right gives Euclidean distance on every fixed bounded set in the limit. The compact translation closure contains the exact choice. The original singleton does not.

This control is about pseudometrics. It does not assert that this example occurs among the arithmetic minorants. Even in the positive theorem the original laws need not themselves be retained. Additional closed restrictions invariant under common translations survive. This includes restrictions on how two proposed solutions are related.

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28

# V88 · From one bad reduction to quadratic precision

[Explicit construction](deepproof.md) · [Zero-rate endpoint](deepvalue.md) · [Lean boundary and checks](deepchecks.md) · [Previous metric argument](wirelift.md)

## 1 · What is at stake

Take two independent equality wires crossing at right angles. The test asks whether changing their coefficients by multiples of a prime can lower their geometric value. If one example exists, then examples exist at **every sufficiently large binary size**, agreeing with the correct coefficients to a number of prime powers quadratic in the number of copies. Their values still lose a fixed amount per copy.

This is conditional amplification. We have no example with the required initial geometric loss. The construction bypasses both law selection and a limiting argument in the local rate. It needs no arithmetic inequality for the geometry.

## 2 · Statement

Use one number field $K$, $O=\mathcal O_K$, a nonzero prime ideal $\mathfrak p$ and one homogeneous geometric log functional $H$ with the [ERH §4.2][erh] rules. In particular use translation invariance, additivity on products, monotonicity under local maps, and the ordinary sum inequality at half the perimeter of the convex hull. Denote by $D(q)$ the tensor
$$
 D(q)_{l,r,t,b}=\mathbf 1_{l=r}\mathbf 1_{t=b}
$$
on the four unit-axis sites with $q$ letters on each leg. Let $U$ on this format have coefficients in $O$ and satisfy
$$
 U\equiv D(q)\pmod{\mathfrak p},\qquad
 \delta=4-H(U)/\log q>0,\quad q\ge2.
$$
This suffices for arbitrary $v$-integral lifts over $K$ by clearing denominators with a multiplier equal to one modulo $\mathfrak p$ as in [anchors §4](anchors.md).

For **each** $0<c<G_1(\delta)$, where $G_1(x)=\frac23(\sqrt{1+3x/2}-1)^2$, there are constants $\kappa,C>0$ such that for every sufficiently large integer $n$ there is an explicit integral array $Z_n$ with
$$
 \boxed{\begin{aligned}
 Z_n&\equiv D(2^n)\pmod{\mathfrak p^{b_n}},\qquad b_n\ge \kappa n^2,\\
 H(Z_n)&\le (4-c)n\log2,\\
 \log(1+\operatorname{house}(Z_n))&\le C n^2 .
 \end{aligned}}
\tag{76}
$$
The house is the maximum absolute value over entries and embeddings. The sum of the houses also has log size $O(n^2)$ since there are $2^{4n}$ entries. The constants depend on the input, including the chosen loss. The lower bound retained is quadratic in small $\delta$ to leading order, since $G_1(\delta)\sim3\delta^2/8$. No optimality claim is intended.

The order of the coefficient bound cannot be decreased at this precision. Some entry $a$ of $Z_n-D(2^n)$ is nonzero by the strict geometric loss. Its nonzero integer field norm is divisible by $(\# O/\mathfrak p)^{b_n}$, since $(a)\subseteq\mathfrak p^{b_n}$. Thus $\log(1+\operatorname{house}(Z_n))\ge b_n\log(\# O/\mathfrak p)/[K:\mathbb Q]$.

## 3 · Why this matters for the comparison

Consequently the full lift criterion is equivalent to the absence of (76) for **all** positive $c,\kappa,C$. In the reverse direction any such array already gives a bad lift. In the forward construction no hypothesis about one privileged optimizer or unknown family of compatible local distributions is used. At $K=\mathbb Q$ and $p=2$ this concerns [Eto's (Ex)][ex]. For the converse test it is enough to rule out (76) even on one prescribed unbounded sequence of $n$.

This pinpoints a quantitative version of the obstruction. A one-prime condition that excludes **only** the quadratic-precision, bounded-height arrays in (76) for this input would already suffice for existence of a normalized price at that place by [anchors](anchors.md). A common product inequality across places remains an additional requirement. See [the distinction between the two depth regimes](deepvalue.md).

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[ex]: https://hexagonmath.org/pdf/2612.04265v2#page=38

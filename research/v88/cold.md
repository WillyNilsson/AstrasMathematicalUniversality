# V88 · One construction at the exact Euclidean width

COLD-088. [`V88.Radial.cold`](lean/V88/Cold.lean) is a term of OpenAI's original `ColdPrice K` type. It takes any AAC `GeodesicFunctional` on the ring of integers of a number field with `IsHomogeneous` and `IsCurved`. It needs no assumption of minimality or Liouville homogeneity. It uses [the full price construction](price.md) and the [fixed calibration](rigidity.md). There is no averaging and no extra data copy.

**Precise preservation.** Let $C(x_0,x_1)=(x_0/\sqrt2,x_1)$ be the [linear calibration](lean/V88/Fixed.lean). For every full finite OpenAI layout $L$ and every array $T$ in the number field choose $d\ne0$ in its ring of integers clearing all denominators, and write $U=dT$. The returned functional satisfies
$$
 P_F(L,T)=\log_{\bot} F\big(C_*\,\operatorname{classOf}(\operatorname{rel}L,U)\big).
$$
This is [`cold_field`](lean/V88/Cold.lean). The partitions are the actual site equivalences of $L$. Pushing puts the sites at their calibrated locations. Zero gives bottom. The formula holds for every choice of such a denominator.

**Geometric step.** The V87 triangle argument and the OpenAI Gaussian calculation give equal widths on triples, including repeats. Here is a different reduction for general supports from the hand proof by a fan. For a finite planar set with at least four points, take four of them. By Radon's theorem their points split into two parts with intersecting convex hulls. The smaller part has one or two points, say $a,b$ with repetition allowed. Write $s$ for the remaining set, so $[a,b]$ meets its convex hull. Both widths $V$ satisfy
$$
 V(s\cup\{a,b\})+V(s)=V(s\cup\{a\})+V(s\cup\{b\}).
$$
For the [Gaussian integral](lean/V88/GaussianWidth.lean), at least one of the two projections is at most the maximum on $s$. This gives the identity before integration. For the [AAC rate](lean/V88/Polygon.lean), the two Minkowski sums in the equation have the same convex hull. The only possible extra point on the right is $a+b$. If $z\in[a,b]$ belongs to the hull of $s$, write $a+b=z+(a+b-z)$ and the second summand still belongs to $[a,b]$. Use AAC's Minkowski additivity and hull invariance. [Induction](lean/V88/Radon.lean) applies even when $a=b$, since then the equation says the redundant point can be removed. This identifies the widths on every nonempty finite set. Finally [Dilation](lean/V88/Dilation.lean) checks that the two ways of pushing sites commute, so homogeneity passes to the field price.

**Scope and prior work.** Crossing rigidity and mean width are already part of OpenAI's [Euclidean tensor geometry argument](rigidity.md). See also Tokuhiro Eto, [*The Integers We Thought We Knew*, v2](https://hexagonmath.org/pdf/2612.04265v2), for the comparison of the geometric and spectral normalizations. This checkpoint checks a passage from the actual earlier AAC functional interface to the actual OpenAI price interface. It does not establish an inverse on all prices, coincidence of separately selected witnesses, or any of the arithmetic estimates. Those require additional hypotheses and arguments.

# V88 · Exact conversion between the two pressures

[Statement](calculus.md) · [Exterior construction](localwedge.md) · [Symmetric construction](localpowers.md)

The two formulas use different measures but the same priced determinants. In what follows dilate **only positions**, keeping scores and absolute values fixed. For $d\ge0$ write
$$
 J(d)=\mathbb E f(dZ_{\rm L}),\quad J(0)=f(0).
$$
Choose a basis $B$ attaining $f(0)$ and let $R_B(d)$ be the symmetric pressure at this dilation with coordinate frame $B$. Suppose all maximizers at zero have the same total position. This is equivalent to $f=f_B$ near zero since the list is finite. It includes coincident ties.

Then
$$
 \boxed{ R_B(d)=\sum_{j=0}^\infty 2^j\big(J(2^{-j}d)-J(0)\big),\qquad
 J(d)=J(0)+R_B(d)-2R_B(d/2) . }
 \tag{1}
$$
The baseline in the second identity is necessary. A change of ambient frame changes the exterior pressure by a constant and leaves the coefficient problem in the specified chart the same.

## Proof

Write $D_a(z)=az$ and let $\ell$ denote the logistic law in the plane from [ATG B.1][atg]. On the punctured plane,
$$
 \nu=\sum_{j\ge0}2^j(D_{2^{-j}})_*\ell .
$$
Indeed, the sum has finite second moment. Each positive unit projection tail is
$$
 \sum_{j\ge0}\frac{2^j}{e^{2^jt}+1}
 =\frac{1}{e^t-1}\qquad(t>0)
$$
by telescoping, with remainder $2^m/(e^{2^mt}-1)\le4/(2^mt^2)$ after $m$ terms. See [V88.Valued.dyadic_tail](lean/V88/DyadicLaw.lean). By the uniqueness argument in [ERH §7.4][erh] the measures agree. More explicitly the projections give the integrals of $1-\cos(u\cdot z)$, and applying the Laplacian in $u$ gives the Fourier transform of the finite symmetric measure $\|z\|^2\,d\nu$. This determines the measure off zero.

Integrate the nonnegative function $f(dz)-f_B(dz)$ and use symmetry of $\ell$. Each term gives $2^j(J(2^{-j}d)-J(0))$. The local vanishing and the exponential tails give a finite sum. For example, if the excess vanishes on the ball of radius $\rho$ and has Lipschitz constant $L$, it is bounded by $L(\|z\|-\rho)_+$. The bound $\Pr(\|Z_{\rm L}\|>t)\le4e^{-t/\sqrt2}$ then gives a tail after $m$ terms of at most
$$
 4\sqrt2 Ld \frac{e^{-2^m\rho/(\sqrt2 d)}}{1-e^{-2^m\rho/(\sqrt2 d)}}\qquad(d>0).
$$
Subtracting the series at $d/2$ proves the inverse identity.

If two maximizing bases have different total positions, every optimal chart has infinite $R_B(d)$ for $d>0$. The excess dominates the positive part of a nonzero linear function. The series still holds in the extended sense. For the inverse, decrease every nonbasis intercept by $\epsilon>0$. This gives a unique maximizing basis. Use the **combined** right hand side of (1) at those scores and then let $\epsilon$ decrease to zero. The error in $J(d)$ is at most $r\epsilon$. Forming a difference of two infinite values would be invalid.

As a sign and scale check, take one coordinate and a tap $cY$, distance $d>0$ and positive effective gap $a=\sigma-b+\alpha(c)$. Then $J(d)-J(0)=d\log(1+e^{-a/d})$ and $R_B(d)=-d\log(1-e^{-a/d})$. The factor 2 in (1) multiplies the second pressure, while the determinant penalty stays fixed.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=50

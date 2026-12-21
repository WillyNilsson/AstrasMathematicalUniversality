# V88 · The finite alphabet replaces the geometric series by a polynomial

[Statement](alphabet.md) · [Integral operations](readings.md) · [Layer proof](levels.md)

## 1 · A measure for a single reading

For $s>0$ put
$$
 A_p(s)=\frac{1}{e^s-1}-\frac{p}{e^{ps}-1},\qquad
 D_p(s)=-A'_p(s)=\frac1{4\sinh^2(s/2)}
                  -\frac{p^2}{4\sinh^2(ps/2)} .
$$
We have $A_p(0+)=(p-1)/2$. The positive density $D_p$ is finite at zero, decays exponentially at infinity and is strictly decreasing on the positive ray. Positivity follows by comparing $\sinh(px)$ with $p\sinh x$. For the derivative compare $x^3\cosh x/\sinh^3 x$ at $x=s/2$ and $px$. This last function is decreasing, since
$$
 3x+2x\sinh^2x-3\sinh x\cosh x>0.
$$
The left side starts at zero and has derivative $4\sinh x(x\cosh x-\sinh x)>0$ on $x>0$.

Give radii $R>0$ mass density $-2R D'_p(R)$, take the rotation-invariant probability on each sphere in three dimensions, and project to the plane. A linear coordinate on the sphere is uniform on $[-R,R]$, so the projected measure $\nu_p$ has marginal density $D_p(|s|)$. Its mass is $p-1$, with no mass on rays. This also proves uniqueness by the uniqueness of Fourier transforms, since all scalar projections have been specified. This construction is related to the spherical realization of the Bose measure in [SAC §7.6][sac]. The subtraction is what gives a finite measure here.

For $d>0$ and $t\ge0$ the integrated tail gives
$$
 \int (dz_1-t)_+\,d\nu_p(z)
  =d\log\sum_{j=0}^{p-1}e^{-jt/d}=g_{p,t}(d).
\tag{1}
$$
Indeed $A_p(s)$ is minus the derivative of $\log\sum_{j=0}^{p-1} e^{-js}$. Set $g_{p,t}(0)=0$. At $t=0$ the formula gives $d\log p$.

## 2 · Arbitrary full records and one reading

For one nonzero form $l_i$, change coordinates to make it the first coordinate, at all full records. All other coordinates give independent labels. For a single full record and one report the matrix in [alphabet (1)](alphabet.md) is a diagonal with multipliers $u^j$ times a unit Vandermonde matrix. Thus the finite price is exactly $g_{p,t}(d)$ by the direct sum rule. For several full records the residual price is
$$
 R(X;\{(l,y,t)\})=\int (z\cdot y-h_X(z)-t)_+\,d\nu_p(z) .
\tag{2}
$$

To see this for $t>0$, apply the decomposition (2) of [readings](readings.md), now to the first coordinate alone. The comparison with a direct reading at $y$, the reduction to one maximizing vertex of $X$, and the weak-star compactness argument of [anglesplit §§2–4](anglesplit.md) apply verbatim. The corresponding singleton function is convex by placement convexity and bounded by the direct reading. The prescribed radial two-point total is (1), exponentially small in $1/d$ after division by $d$ as $d\downarrow0$. Thus the [uniqueness argument](recoverprofile.md) applies. In polar coordinates let $\rho_p$ be the pushforward of $\nu_p$ by Euclidean norm. The common density with respect to $d\sigma$ is
$$
 f_{p,t}(s)=\pi^{-1}\int (Rs-t)_+\,d\rho_p(R).
$$
Here $\pi$ in the denominator is the circle constant. This gives (2). For $t=0$ use the full-record rule, or take limits from inside the score interval. A zero form has zero increment.

When the forms in a sublist are independent, one simultaneous basis change shows that (2) adds over the sublist. For a polygon sector, take $X=\{h e_b\}+T K_b$ and send $T$ to infinity. In (2) the integrand then vanishes outside $\Gamma_b$ and stays unchanged inside it. Dominated convergence gives the same formula restricted to that arc, with $h_X(z)$ replaced by $h z\cdot e_b$. This is an equality on each fixed arc, even though we did not assume any rotation invariance of $P$.

[sac]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=78

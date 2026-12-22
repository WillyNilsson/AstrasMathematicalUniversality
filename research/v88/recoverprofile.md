# V88 · Recovering a directional density from two-site prices

[Statement](twoletters.md) · [Directional reduction](anglesplit.md) · [Both sides](bothsides.md)

The Mellin and Fourier argument here, including its noninteger exponent and multiplier recurrence, is adapted from [OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, Lemma 7.13, pp. 78–80](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=78). That lemma concerns additive angular families with a prescribed Bose total. Here we start with a density from a common subsequence of polygons and use Smith data with linear growth at infinity. We include the argument to specify exactly what is being used.

## 1 · A uniqueness lemma

Suppose $f_u(s)$ is measurable in the circular direction $u$, nonnegative, zero on $s\le0$, and $k$-Lipschitz in $s$. Suppose for every unit vector $e$ and every $r>0$
$$
 \int f_u(r e\cdot u)\,d\sigma(u)=g(r),\qquad d\sigma=d\theta/2.
\tag{1}
$$
Assume $g(r)=O(r e^{-c/r})$ near zero for some $c>0$. Then outside one null set $f_u$ is **the same function** $f$ for every direction. This step is independent of geometry.

For a real noninteger $s>1$, take
$$
 M_s(u)=\int_0^\infty f_u(x)x^{-1-s}\,dx,\qquad
 A_s=\int_0^\infty g(r)r^{-1-s}\,dr .
$$
The second is finite by the assumption at zero and the linear bound at infinity. Integrate (1) with that weight in $r$. Tonelli and substitution on the positive half-circle give
$$
 \int (e\cdot u)_+^s M_s(u)\,d\sigma(u)=A_s.
\tag{2}
$$
Use zero for the integrand where the projection is nonpositive. Averaging over $e$ shows $M_s\in L^1$. The Fourier coefficients of the kernel are nonzero at **every** integer frequency. Indeed put
$$
 c_j=\int_{-\pi/2}^{\pi/2}\cos^s\theta\cos(j\theta)\,d\theta.
$$
Both $c_0,c_1$ are positive. Integrating the derivative of $\cos^{s+1}\theta\sin((j+1)\theta)$ gives
$$
 (s+j+2)c_{j+2}=(s-j)c_j \quad(j\ge0).
$$
Nonintegrality is the reason no mode is lost. Negative indices agree by symmetry. Thus (2) forces every nonconstant Fourier coefficient of $M_s$ to vanish. Trigonometric polynomial density gives $M_s$ constant almost everywhere.

Apply this to a countable dense set of noninteger $s>1$, including $3/2,5/2$. Off one null set, every pair of directions has equal transforms at all those $s$. Under $x=e^t$ the finite measures with densities $f_u(e^t)e^{-2t}$ have exponential moments for parameters in $[-1/2,1/2]$. Their bilateral Laplace transforms agree on a dense subset of the open interval by the equalities just obtained. They agree throughout it by continuity and on the corresponding complex strip by analyticity. Uniqueness of Fourier transforms of finite measures gives equality of the measures. Continuity in $x$ gives equality of the functions everywhere.

The condition near zero matters for this inversion. For example $f_u(x)=(1+\epsilon\cos(3\theta))x_+$ for $0<\epsilon<1$ gives $g(r)=r$ in (1), since $c_3=0$ at $s=1$. The density is not constant in direction. In [the two-label theorem](twoletters.md) the prime-to-$p$ part was handled separately by the ordinary cut formula. We do not apply the uniqueness lemma to it.

## 2 · The one-dimensional inverse

For the common $f$ the circle integral is
$$
 g(r)=\int_0^{\pi/2}f(r\cos\theta)\,d\theta
     =\int_0^r\frac{f(t)}{\sqrt{r^2-t^2}}\,dt .
$$
Integrate again, this time against $r/\sqrt{s^2-r^2}$ on $(0,s)$. The inner integral from $t$ to $s$ is $\pi/2$ by substituting $r^2=t^2+(s^2-t^2)u$. Thus the result is $(\pi/2)\int_0^s f(t)\,dt$. Differentiate to obtain [formula (1)](twoletters.md). The inversion proves uniqueness and supplies an ordinary integral without an endpoint derivative,
$$
 f(s)=\frac{2}{\pi}\int_0^{\pi/2}\cos\theta
 \left[g(s\cos\theta)+s\cos\theta\, g'(s\cos\theta)\right]d\theta .
\tag{3}
$$
For the Smith data $g'$ is the entropy of probabilities proportional to $\exp(-\ell_i/r)$ and is bounded by the log rank. This justifies differentiation after the substitution $r=s\cos\theta$. The nonnegative convex profile is obtained from the proof, with no numerical inversion assumption.

## 3 · Why the logistic vector reappears

For a single two-by-two interaction with $\ell_1=0,\ell_2=a>0$, take the rotationally invariant vector $Z$ of [ATG Theorem B.1][atg]. A one-dimensional integrated tail gives
$$
 \mathbb E[(rZ_1-a)_+]=\int_a^\infty\frac{dt}{1+e^{t/r}}
 =r\log(1+e^{-a/r})=g(r).
$$
For its radial variable $R=\|Z\|$ take $f(s)=\pi^{-1}\mathbb E[(R s-a)_+]$. This satisfies the circle integral with $d\sigma=d\theta/2$ since the uniform angular probability is $d\theta/(2\pi)$. Finiteness of the first moment follows from the coordinate tails. By the inverse this is the common profile. Substitution in the arbitrary-support formula gives [twoletters (3)](twoletters.md).

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97

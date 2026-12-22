# V88 · Inserting one form with a determinant cost

[Statements and notation](calculus.md) · [Exterior sectors](localwedge.md) · [Symmetric sectors](localpowers.md)

## 1 · One number for all representations

At a fixed momentum let $w_i=C_i(z)$. Append a nonzero vector $u$ of weight $a$. For each old basis $D$, write $u=\sum_{i\in D}d_i v_i$. Set
$$
 g_D=\min_{i:d_i\ne0} (w_i+\alpha(d_i)),\qquad g=\max_D g_D .
$$
**Every** old basis $B$ maximizing (1) gives $g_B=g$. The best value **using** the new vector is $f+a-g$, hence the increase of (1) is $(a-g)_+$.

Indeed, expand any new determinant containing $u$ using its expression in $D$. One nonzero term has absolute value at least that of the determinant. If it uses $i$, replacing $u$ by $v_i$ gives an old basis. The new value is bounded by $f+a-w_i-\alpha(d_i)\le f+a-g_D$. This argument works for any expression, including a redundant one. Conversely use $B$ and replace a minimizing $i$ there by $u$. Its determinant is exactly the old one times $d_i$ up to sign. This attains $f+a-g_B$. The two bounds prove the claim, including ties. See [V88.Valued.threshold](lean/V88/ThresholdMinor.lean) with the absolute value raised to $\lambda$.

## 2 · Supplying the threshold simultaneously at every momentum

A pair is an affine function, representing a point and score. Say a signal is supplied on a convex piecewise affine profile if we can include copies at all essential affine pieces at no increase of the optimized pressure, also with extra signals present. The two applications justify the following operations separately.

1. Duplicate a signal at an available pair. Move a duplicate to any pair dominated by the maximum of the available pairs. This uses convexity and downward closure. Indeed a dominated pair belongs to the convex hull of those pairs plus the downward vertical ray. A strict separating normal would have nonnegative vertical coordinate, which can be made positive by perturbation, and normalized to $(z,1)$, a contradiction.
2. Scale a signal by $d\ne0$ and shift the supplied profile up by $\alpha(d)$. At a common pair add signals with integral coefficients. In particular one can supply $\sum d_i v_i$ at any pair below **all** the profiles shifted by $\alpha(d_i)$ for the nonzero terms. This works also for denominators. The shift is paid on each homogeneous leg before using the integral addition map.
3. Enlarge the profiles of **all** old signals, and also of the new one on the enlarged side, by the same sum $Z$ of positive parts of affine functions. When proved available this adds the same constant to both pressures, so cancels in a difference. For symmetric coefficients we use only segments with strictly negative intercept.

Use every affine function $C_i+\alpha(d_i)$ arising from a nonzero term in §1 over the finite list of bases. After an arbitrarily small perturbation of the old intercepts, any two such functions with different slopes have distinct intercepts. For each distinct pair take the positive part of their difference oriented with negative intercept. Sum these terms to get $Z$. Functions identical everywhere can be merged.

For every $D$, $Z+g_D$ is convex. On a generic line a downward jump in slope when the minimizing piece changes is canceled by the segment for that pair. The other added jumps are nonnegative. This argument also works for coincident break hyperplanes by taking the two active pieces on opposite sides. Continuity gives the result on every line. Thus $Z+g=\max_D(Z+g_D)$ is convex. Each essential affine piece of $Z+g_D$ is a global minorant of it, hence lies under **each** shifted profile $Z+C_i+\alpha(d_i)$ for $i$ used in $D$. By steps 1 and 2, the old enlarged list supplies $u$ on $Z+g$. It suffices to add copies at the essential pieces of $Z+A$, where $A$ is the new pair. Duplicate labels may always be kept distinct.

The applications bound this last increment from above by a one-dimensional **signal** calculation, still with planar momentum. They establish equality only after continuing the sequence of insertions to a system where the answer is known. Convexification here adapts [ERH §7.5.3][ins] to the shifted pieces. The shift depends on the basis, even for the same old vector.

[ins]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=53

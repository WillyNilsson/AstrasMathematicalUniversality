# V88 · What can distance agreement tell us?

PLACEMENT-088 and FOUR-088. The one-triangle transfer is [checked in Lean](lean/V88/One.lean). Sections 2–5 are geometric arguments for review. We distinguish arbitrary norms from the additional requirements on a tensor functional. The examples of non-Euclidean norms below are tests of the metric argument alone.

## 1 · One placement for one triangle

Take a norm $\nu$ on the real plane and nonnegative numbers $a,b,c$ satisfying $|a-b|\le c\le a+b$. Choose a unit vector $e$ and set $u=ae$. Let $v$ move from $be$ to $-be$ on the radius-$b$ circle. For instance, in a basis starting with $e$, normalize the nonzero vector $(1-2t,t(1-t))$ by its norm, then multiply by $b$ for $0\le t\le1$. The continuous function $\nu(v-u)$ has endpoint values $|a-b|$ and $a+b$. This includes the cases $a=0$ and $b=0$.

Apply this to the actual norm of AAC's geodesic functional. In `V88.One.one_placement` the sites are chosen **before** the alphabets and reports. The OpenAI centered price at the trivial absolute value and the log of the homogeneous AAC layout size at $1$ agree on all V87 duplicated pairs of reports with constant fibre sizes and injective joint report. The coefficient is one. The proof uses the individual V87 price formulas. It still uses their displacement $x-y$ on one side and $u-v$ on the other. The sites may be chosen afresh for a new triangle. There is no prescribed rotation.

## 2 · A fourth direction can always be matched too

**Claim.** For any norm $\nu$ on $\mathbb R^2$ and any four or fewer directions there is one invertible real linear map $T$ with $\nu(Tp)=|p|_2$ on all the specified lines. Lines are unoriented. The map can depend on the set.

It suffices to fill out the list to four distinct lines. First assume the unit circle is smooth with strictly positive curvature. Use Euclidean unit representatives
$$
 u,\ d,\ v,\ w,\ -u
$$
in counterclockwise order, with consecutive gaps $\delta,\gamma,\kappa,\varepsilon$ summing to $\pi$. Choose the cyclic start so that $\delta\le\gamma+\kappa$ and $\gamma\le\delta+\varepsilon$. Indeed put the largest gap last. If the first inequality fails, move the first gap to the end. Both then hold.

Put $S=\sin(\delta+\gamma)$. Resolution in the basis $u,v$ gives
$$
 w=\alpha v-\beta u,\qquad d=\lambda u+\mu v,\qquad
 (\alpha,\beta,\lambda,\mu)=S^{-1}(\sin\varepsilon,\sin\kappa,\sin\gamma,\sin\delta).
$$
All four coefficients are positive. As $u,v$ are independent, $|\alpha-\beta|<1<\alpha+\beta$. Taking the determinant of $d,w$ and using the gap inequalities gives
$$
 \alpha\lambda+\mu\beta=\sin(\gamma+\kappa)/S
 \ \ge\ \max(\lambda,\mu). \tag{1}
$$

Let $A$ move once around the target unit circle, by increasing polar angle. For each $A$ find $B$ on the open positive half-circle from $A$ to $-A$ such that $C=\alpha B-\beta A$ is on the unit circle. The endpoint norms are $|\alpha-\beta|$ and $\alpha+\beta$. At any solution the order is $A,B,C,-A$, since $C$ lies in the open cone from $B$ to $-A$. Write $\ell_P=D\nu(P)$ for the outward norming form of a boundary point. The normals rotate strictly in the same order, antipodal points having opposite normals. Thus the positive tangents at $B$ and at $A$ both pair strictly positively with $\ell_C$. Every crossing of level one as $B$ moves forward is upward. This proves uniqueness. The implicit function theorem gives a smooth periodic choice and
$$
 \alpha\ell_C(B')=\beta\ell_C(A')>0.
$$
Hence $B$ also moves forward. Both $B$ and $C$ wind once since their angles remain strictly between those of $A$ and $-A$. Monotonicity of $C$ is unnecessary.

Define $T_t u=A(t),T_t v=B(t)$ and $D=T_t d=\lambda A+\mu B$. The determinant of $T_t$ is positive. We need the **direction** of $D$ to travel forward. Strict convexity gives $\ell_A(C)>-1$ and $\ell_B(C)<1$. Substituting for $C$ and using (1) gives
$$
 \ell_A(D)>(\alpha\lambda+\mu\beta-\mu)/\alpha\ge0,\quad
 \ell_B(D)>(\alpha\lambda+\mu\beta-\lambda)/\beta\ge0 .
$$
Since $\ell_P(P)=1$ and $\ell_P(P')=0$, the identity $\det(Q,P')=\ell_P(Q)\det(P,P')$ holds for $P=A,B$. It follows that
$$
 \det(D,D')=\lambda\ell_A(D)\det(A,A')+\mu\ell_B(D)\det(B,B')>0.
$$
The path of $D$ is therefore a positive radial graph winding once.

Now the signed area
$$
 q(p)=\tfrac12\int_0^{2\pi}\det(T_t p,T'_t p)\,dt
$$
is a quadratic form in $p$. At $u,v,w$ it equals the area of the target ball since $A,B,C$ traverse its boundary with winding one. A homogeneous quadratic vanishing on three distinct lines is zero. Hence $q$ is that area times $|p|_2^2$. The graph for $D$ encloses the same area as the ball. If the two boundaries missed each other, one radial function would be strictly larger everywhere, impossible by integration. A contact supplies the desired $T_t$.

For an arbitrary norm, approximate it uniformly on the Euclidean circle by smooth norms of positive curvature. For detail, approximate the dual ball by symmetric polygons with vertices $\pm f_i$, then use
$$
 \nu_{m,\tau}(p)=\left(\sum_i f_i(p)^{2m}+\tau |p|_2^{2m}\right)^{1/(2m)}
$$
with $m$ large and $\tau>0$ sufficiently small for each polygon and $m$. The positive Euclidean term makes the Hessian of the power positive definite off zero. The normal level set is regular by homogeneity. The images of $u,v$ stay bounded by uniform equivalence of the approximants with the Euclidean norm. Pass to a convergent subsequence of maps. A rank-one limit would give $\nu(Tp)^2$ equal to a squared linear form, which cannot agree with $|p|_2^2$ on three lines. The rank-zero case is immediate.

## 3 · Five directions can already fail

For $0<\eta<1$ consider the smooth, strictly convex norm
$$
 \nu_\eta(z)^4=(1-\eta)|z|_2^4+\eta(z_1^4+z_2^4).
$$
It is the fourth-power sum of scaled norms and tends uniformly to the Euclidean norm on the circle. An exact linear match on five distinct lines forces the homogeneous quartic $\nu_\eta(Tp)^4-|p|_2^4$ to be identically zero. This would give an isometry. Yet the parallelogram identity at the coordinate vectors would require $2\sqrt{4-2\eta}=4$.

Thus four is the largest universal guarantee. This makes four exact matches weak evidence for the existence of an isometry of a *general* normed plane.

## 4 · A test with two six-pair experiments, using only two terms at a time

Fix one common linear placement. In an original experiment compare the subarrays with just two cards. Divide their log prices by $\log2$. When only the first coordinate differs, the result is $a=\nu(Tx)$. When only the second differs, it is $b=\nu(Ty)$. If both differ it is $W=(a+b+c)/2$ where $c=\nu(T(x-y))$. Indeed the two terms share a binary label exactly at the sites where they differ. Unchanged sites carry a pure factor. Examples in order are $(0,1),(2,1)$, then $(0,1),(0,2)$, then $(0,1),(1,0)$. These are subarray measurements. The single price of the full six-term sum does not supply them.

Use $(x,y)=((1,0),(0,1))$ for all three readings and $(x',y')=((1,1),(2,1))$ for the first two. Recover $c=2W-a-b$. The resulting five lines are distinct. Their target lengths are $1,1,\sqrt2,\sqrt2,\sqrt5$, respectively, after recovery.

**Tolerance check.** For $\eta=1/2$ at least one of the five *raw* readings in units of $\log2$ must miss its Euclidean target by more than $1/400$. Here are details valid for any $T$. Write $r(\theta)=\nu_\eta(T(\cos\theta,\sin\theta))^4-1$. Then
$$
 r=A+B\cos2\theta+C\sin2\theta+D\cos4\theta+E\sin4\theta .
$$
If the five sampled residuals have modulus at most $e$, the first four give $|A+D|+|B|\le e$ and $|A-D|+|C|\le e$. With $p=\cos2\theta,q=\sin2\theta$, the sum without the last term is $(A+D)p^2+(A-D)q^2+Bp+Cq$. Its modulus is at most $(|p|+|q|)e$. At the fifth angle $p=3/5,q=4/5$, so $|E|\le5e/2$ using $\sin4\theta=24/25$. Hence $\|r\|_\infty\le4e$.

In the opposite direction set $b_*=\|r\|_\infty$. If $b_*<1$, $T$ is invertible and
$$
 \nu_\eta(z)^2/\sqrt{1+b_*}\le |T^{-1}z|_2^2
     \le \nu_\eta(z)^2/\sqrt{1-b_*}.
$$
Average this quadratic form over quarter turns. It becomes a multiple of $|z|_2^2$ while the two bounding functions are unchanged. Compare the unit axis on the left with the unit diagonal on the right. This forces $(1-b_*)/(1+b_*)\le1-\eta/2$, or $b_*\ge\eta/(4-\eta)$, also true when $b_*\ge1$. Thus for $\eta=1/2$ one needs $e\ge1/28$. Errors of at most $1/400$ on the five readings cause at most $4/400$ absolute error on the recovered difference length, and relative error at most $\sqrt2/200$ on all five lengths. But $(1+\sqrt2/200)^4-1<1/28$.

This lower bound on mismatch is purely metric. To use it against an actual tensor construction one would first need an admissible functional having that norm.

## 5 · Passing every finite test

If every finite set of directions admits a linear match, include the two basis directions in every test. Both columns then lie on the compact target unit circle. The remaining equalities cut out closed subsets of this compact product with the finite intersection property. Their intersection supplies one map preserving every length, automatically an isomorphism. The converse follows by restriction.

There is also a quantitative check. If a Euclidean angular $\delta$-net of lines ($\delta<\pi/2$) has length errors at most $e<1$ under one $T$, write $M=\sup_{|p|=1}\nu(Tp)$. A norming functional at the maximum pulls back to a covector of Euclidean length $M$ pointing along a maximizer. Therefore $M\le (1+e)/\cos\delta$. At any sample, a norming functional pulls back with radial component at least $1-e$ and transverse component of modulus at most $\sqrt{M^2-(1-e)^2}$. Evaluating toward a nearest direction gives
$$
 \inf_{|p|=1}\nu(Tp)\ \ge\ (1-e)\cos\delta-\sin\delta\sqrt{M^2-(1-e)^2}.
$$
This controls every direction as the mesh and errors go to zero. A weighted sum of rotated lengths in [V87](../v87/translation.md) has different quantifiers and does not provide such a linear placement.

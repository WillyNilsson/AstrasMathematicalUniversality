# V87 · Recovering a distance from local charges

CHARGE-087, HEIGHT-087 and REES-087. The main formal statements are in [the joint Lean build](lean/README.md). [Sources](sources.md) fixes the two editions and their notation. [Profiles](profiles.md) gives a counterexample to uniqueness at finite depth.

**Question.** Suppose a local experiment returns one number for a direction and a reference. Which part of the underlying geometry can be reconstructed from those numbers alone?

**Answer in this setting.** They specify a smallest possible distance. Every admissible realization agrees with the generic distance on the zero-height locus. Even outside that locus, three entries of the table at increasing depth suffice to recover a generic distance on the closure of the finite-height points. At a fixed depth two different nonpositively curved geometries can give exactly the same entire table.

## 1 · What is being compared

In this note AAC means the Sernau and Claude edition of Alpöge, Anonymous and Claude. Let $X$ be a CAT(0) cone in its sense. Write $o$ for the vertex, $d$ for distance, and $x\mathbin{\dot+}y$ for twice the geodesic midpoint. There is a polarization

$$
\langle x,y\rangle=\tfrac12(\|x\|^2+\|y\|^2-d(x,y)^2).
$$

It need not be bilinear. In particular no association of a sum of three terms is implicit. We use $d(sx,sy)=s\,d(x,y)$ for $s\ge0$, homogeneity of the polarization in either argument and the parallelogram identity $\|x\mathbin{\dot+}y\|^2+d(x,y)^2=2(\|x\|^2+\|y\|^2)$.

A charge table is the actual AAC class `CatZeroCone.BusemannPairing X 1`. Absorb the positive place weight into the outside sum. For $B(x,y)$ the **direction comes first**. Its axioms say

* $B(x,y)\ge\langle x,y\rangle$ and $B(tx,y)=tB(x,y)$ for $t\ge0$.
* With $\Delta_B(a,b;x,y)=B(a,x)-B(b,x)-B(a,y)+B(b,y)$,
  $$
  2\Delta_B(a,b;x,y)\le d(a,b)^2+Q_B(x,y)^2,\qquad
  Q_B(x,y)^2=\|x\|^2+\|y\|^2-2B(x,y).
  $$

AAC proves $B(x,x)=\|x\|^2$, $B(x,0)=0$ and $|B(x,y)|\le\|x\|\|y\|$. Scaling $a,b$ together gives $\Delta_B\le d(a,b)Q_B(x,y)$, with $Q_B$ the nonnegative root. Thus $Q_B$ can be computed from just $B(x,x),B(y,y),B(x,y)$. It can be asymmetric. We have no triangle inequality for $Q_B$ in general.

On the OpenAI side use the actual `Schanuel.CAT.Ray` and `Space` definitions. Let $R_x(t)$ be rays in a single metric space, of speed $\|x\|$, satisfying

$$
d_{\rm loc}(R_x(s),R_y(t))\le d(sx,ty)
\quad(s,t\ge0).
\tag{1}
$$

This forces a common origin, and $R_{sx}(t)=R_x(st)$. For $\|x\|=0$ the Busemann function is zero. In general their sign convention is

$$
b_x(z)=\lim_{t\to\infty}\|x\|\big(d_{\rm loc}(z,R_x(t))-t\|x\|\big),\qquad
B(x,y)=-b_x(R_y(1)).
\tag{2}
$$

This is the sign in the elliptic RH manuscript, Definition 2.29 and pp. 57–58. We use only specified metric and height hypotheses. The paper also has categorical, filtration and window axioms.

## 2 · Two directions of the representation theorem

Call a pseudometric $r$ on $X$ compatible with $B$ if

$$
r(x,y)\le Q_B(x,y),\qquad \Delta_B(a,b;x,y)\le d(a,b)r(x,y).
\tag{3}
$$

**From geometry to charges.** Assume (1) with a CAT(0) target. Then (2) is an AAC charge table and $r(x,y)=d_{\rm loc}(R_x(1),R_y(1))$ is compatible. Indeed the OpenAI library gives

$$
(t\|x\|)^2+2t b_x(z)\le d_{\rm loc}(z,R_x(t))^2
\le d_{\rm loc}(z,R_x(0))^2+(t\|x\|)^2+2t b_x(z).
$$

Apply the lower bound and (1) with $z=R_y(1)$ and send $t$ to infinity. This gives $B\ge\langle\ ,\ \rangle$. Reparametrization gives homogeneity. The upper bound at time one gives $r\le Q_B$. In the CAT(0) four-point inequality use the two directions at time $t$ and the two references at time one. Divide by $t$ and pass to the squared-distance expression for the Busemann limits to get (3). Young's inequality now implies the AAC four-point axiom.

**From charges to geometry.** Suppose $r$ is compatible and $q:X\to Y$ realizes $r$ in *any* metric space. Then $R_x(t)=q(tx)$ are rays satisfying (1) and (2) holds exactly. To see the key estimates, put $d=d(x,y)$ and $r=r(x,y)$ temporarily. From (3) and its reverse orientation,

$$
(d-r)^2\ \le\ 2(B(x,y)-\langle x,y\rangle)\ \le\ d^2-r^2 .
\tag{4}
$$

The upper bound is direct. For the lower bound add the two ordered excesses. The sum is at least $d^2-dr$ by the second part of (3) with $a=x,b=y$, and the reverse excess is at most $(d^2-r^2)/2$. This also proves $r\le d$. Equality of **one ordered charge** with its generic polarization is equivalent to $r=d$, hence implies equality in the other order too.

On a single half-line $B(sx,tx)=st\|x\|^2$ by the generic lower bound and Cauchy–Schwarz. This proves the ray claim by (4). Next use $\Delta_B(x,0;tx,y)$ in (3) to obtain

$$
t\|x\|^2-B(x,y)\le\|x\|r(tx,y).
$$

In the limit this gives $-B(x,y)\le b_x(q(y))$. For the reverse direction $r(tx,y)^2\le t^2\|x\|^2+\|y\|^2-2tB(x,y)$ suffices. This argument needs no curvature hypothesis.

**The least choice is intrinsic.** Define

$$
r_*(x,y)=\sup_{d(a,b)\le1}\Delta_B(a,b;x,y).
\tag{5}
$$

This is the Lipschitz seminorm of $B(\cdot,x)-B(\cdot,y)$ by homogeneity. The test $a=b$ gives nonnegativity. Swapping $a,b$ gives symmetry, and telescoping gives the triangle inequality. The scaled AAC inequality bounds (5) by $Q_B$. Scaling $a,b$ to unit distance proves the second part of (3). Every compatible distance dominates (5). Quotient out the pairs at distance zero. The result is a metric realization of the table by OpenAI rays. The extra question for a CAT(0) realization is whether **some** compatible distance embeds in a CAT(0) space. For the arithmetic construction we supply such a space in §5. A scalar table that fails this test appears in [Profiles, §5](profiles.md).

Lean proofs are in [Observed](lean/V87/Observed.lean), [RayPairing](lean/V87/RayPairing.lean), [Represent](lean/V87/Represent.lean) and [Scalar](lean/V87/Scalar.lean). In particular `Compatible.squeeze` and `Compatible.represents` are independent of a CAT(0) target.

## 3 · Why two references suffice

For $C=x\mathbin{\dot+}y$ and $m=C/2$ write

$$
g(z)=B(x,z)+B(y,z)-B(C,z),\qquad
J_r=2r(m,x)^2+2r(m,y)^2-r(x,y)^2 .
$$

The triangle inequality gives $J_r\ge0$. If the target is CAT(0), $J_r$ dominates four times the squared distance from $q(m)$ to the midpoint of $q(x),q(y)$ by the midpoint inequality.

**Endpoint estimate.** For every compatible $r$,

$$
(d(x,y)-r(x,y))^2+J_r\ \le\ 2(g(x)+g(y))
\ \le\ 2(d(x,y)^2-r(x,y)^2).
\tag{6}
$$

To see the first inequality put $A=\|x\|^2+\|y\|^2$. The four-point bound gives $B(x,y)+B(y,x)\ge A-dr$. The upper estimates for $r(m,x),r(m,y)$ give

$$
B(C,x)+B(C,y)\le 2\|m\|^2+A-r(m,x)^2-r(m,y)^2 .
$$

Subtract and use $4\|m\|^2=2A-d^2$. For the second inequality use $B(C,x)\ge\langle C,x\rangle=\|x\|^2+\langle y,x\rangle$, and similarly at $y$, then (4). In particular the sum of the two gains is nonnegative, and its vanishing is equivalent to exact distance. The argument does not require either separate gain to have a sign.

**Sharpness of the local constant.** On the Euclidean plane take $R_x(t)=t\|x\|$ on a common ray. This satisfies (1). For $x=(M,1),y=(M,-1)$ the local distance is zero and $d=2$. With $a=\sqrt{M^2+1}$, both gains are $2a(a-M)\to1$. Thus the constant four in $(d-r)^2\le4\max(g(x),g(y))$ cannot be reduced under these local hypotheses. This example does not have bounded gains at all depths and makes no optimality claim in number theory.

See [Secant](lean/V87/Secant.lean) and [Scalar](lean/V87/Scalar.lean). The sharpness example is a hand calculation.

## 4 · A simultaneous arithmetic inequality

Let $B_P$ be one table per place with positive weights $n_P$. Assume the product inequality

$$
\sum_{P\in S}n_P g_P(z_P)\le
\mathcal D=h(x)+h(y)-h(x\mathbin{\dot+}y)
\tag{7}
$$

for any finite $S$ and references in $X$, at finite heights. Equivalently for this proof one can use upper bounds at $x,y$ and a lower bound at $C$. Choose any depths $t_P>0$, independently. Apply (6) at $t_Px,t_Py$ and divide by $t_P$. The gain in the first two arguments scales by $t_P$. Apply (7) twice, only at $z_P=t_Px$ and $z_P=t_Py$. Writing $J_{r_P}(u,v)$ for the expression in §3 gives

$$
\boxed{\displaystyle
\sum_{P\in S} n_P t_P
\left[
\left(d(x,y)-\frac{r_P(t_Px,t_Py)}{t_P}\right)^2+
\frac{J_{r_P}(t_Px,t_Py)}{t_P^2}
\right]\le4\mathcal D .}
\tag{8}
$$

This holds simultaneously for any choice of one compatible distance per place. In particular it holds for $r_*$. No common finite cutoff on the depths or bound on the number of places occurs. For one prime the error in normalized distance is at most $2\sqrt{\mathcal D/(n_Pt_P)}$. For fixed positive depths, places with error above a threshold $\epsilon$ have total weighted depth at most $4\mathcal D/\epsilon^2$. Zero gap gives equality at every place and every depth, including positive-height pairs where the height is affine along the segment.

**Reconstruction using three entries.** Every compatible $r$ is between $r_*$ and $Q_B$, and $Q_B\le d$. Therefore the same distance-only bound holds for $Q_B$. In particular at one fixed prime,

$$
d(x,y)=\lim_{t\to\infty}\frac{
\sqrt{B_P(tx,tx)+B_P(ty,ty)-2B_P(tx,ty)}}{t},\qquad
\langle x,y\rangle=\lim_{t\to\infty} B_P(x,ty)/t.
\tag{9}
$$

For the second formula use positive homogeneity in the **first** argument. There is no assumption of homogeneity in the reference. The result extends to the metric closure of finite-height points. Approximate $x,y$ within $\epsilon$ by $u,v$ of finite height. The normalized $r_*$ is a pseudometric bounded by $d$, so changing the endpoints costs at most $2\epsilon$ independently of depth. Pass to the limit at $u,v$ and then let $\epsilon$ tend to zero. Squeeze the other distances and the directed square root between $r_*$ and $d$.

[Adelic](lean/V87/Adelic.lean), [ReesDepth](lean/V87/ReesDepth.lean), [Recovery](lean/V87/Recovery.lean) and [Scalar](lean/V87/Scalar.lean) contain the general bound, its AAC instance and the limits. Compare OpenAI's elliptic RH manuscript, Theorem 2.37, pp. 39–40. It recovers a displacement **law** with second moments under its own arithmetic system axioms. The argument above recovers distance, with an explicit simultaneous estimate from restricted references. It does not derive that stronger distributional conclusion.

## 5 · Instantiation with actual Rees filtrations

Let $L$ be a number field and $X$ any AAC filtration cone over $L$. Such a cone exists by `AdelicModel.nonempty`. Fix **one** nonzero prime ideal $P$. The weight is $n_P=\log N(P)/[L:\mathbb Q]$. Here are three different operations which should be kept separate.

1. AAC has a reduction in a **varying-prime limit** which is isometric by its construction.
2. Ordinary reduction at a **fixed** $P$ maps to the residue geometry. It preserves norms and contracts distances. We prove additional results for it in [the information note](bridge.md).
3. The pairing $B_P$ in (7) uses the **scaled Rees** construction at that same fixed $P$. This is the one realized below.

At integer level $n$ let $f_n$ be the reduction of a filtration to the quotient of depth $n$, and $\Xi_n$ its adic base filtration. AAC's Rees filtration is $\Xi_n\mathbin{\dot+}f_n(x)$. For a norm-preserving contraction $f$ of cones and an arbitrary base $o$, the paths $R_x(t)=o\mathbin{\dot+}t f(x)$ are rays of speed $\|x\|$ and satisfy (1). Cone addition by $o$ contracts distances, and distance back to $o$ gives the reverse inequality on each ray. The negative Busemann value at $z$ is

$$
-b_y(z)=\langle f(y),z\rangle-\langle f(y),o\rangle .
$$

Indeed squared-distance comparison with $o\mathbin{\dot+}t f(y)$ gives one inequality by dividing by $2t$. For the other, apply the Lipschitz bound for the functional $\langle f(y),\cdot\rangle$ and superadditivity at $o\mathbin{\dot+}t f(y)$, then use the defining limit of $b_y$. These are [Rees](lean/V87/Rees.lean) and [Specialization](lean/V87/Specialization.lean).

Take representatives $x_k$ in AAC, set $q=k!$ and form

$$
Z_{k,n}(x)=q^{-1}\operatorname{Rees}_{P,n}(q x_k).
$$

The local space is OpenAI's pointed ultralimit `Schanuel.CAT.UL` of these finite spaces with base section $Z_{k,n}(0)$. The ultrafilter first takes the limit in $n$ **at fixed $k$**, then in $k$. The space is complete and CAT(0). For completeness the required free ultrafilter condition follows from the first-coordinate projection to $k$. Write $R_P(x)$ for the class represented by $Z_{k,n}(x)$.

The distance limit exists by contraction. The normalized pairing increments at the moving origin $q^{-1}\Xi_n$ have limit **the original AAC** $B_P$ by its tower and rescaling definitions. The mixed bound (3) passes to the limit by the finite four-point estimate applied to the two reduced directions and two translated references. So does $r_P\le Q_{B_P}$. This proves compatibility. By §2 we get the exact identity
$$
B_P(x,y)=-b_{t\mapsto R_P(tx)}(R_P(y))
\tag{10}
$$
using the two actual libraries. In particular we need no exchange of a Busemann limit with an ultralimit, and no exchange of the two arithmetic limits.

See [ReesLimit](lean/V87/ReesLimit.lean), [Realization](lean/V87/Realization.lean) and [Readout](lean/V87/Readout.lean). The time $t$ in (9) is taken **after** both ultralimits. The readings also satisfy the hypotheses for [the integral estimate](profiles.md) by [Asymptotic](lean/V87/Asymptotic.lean).

**A useful boundary.** Two lines through $(1,0)$ and $(1,p)$ over the rationals coincide on ordinary reduction modulo $p$. Their extra intersection over $\mathbb Z/p^n$ has length one for every $n\ge1$, so the contribution of that fixed contact divided by $k!$ tends to zero. This finite lattice picture explains the distinction. It does not exhibit a failure of isometry on arithmetic *information points* under ordinary reduction.

## 6 · The height behind the bound

Use the AAC Lipschitz heights $H_a$ with unmoved lattices. Define $h=\sup_{a\ge0}H_a$, allowing $+\infty$. A finite cap $(x,c)$ means $H_a(x)\le c$ at every scale. The caps form exactly the closure of the AAC height witnesses. One inclusion uses AAC's closure lemma. Conversely the cap set is closed since $H_a$ is continuous, and each witness lies in it. The entire family is recovered as

$$
H_a(x)=\inf_{(u,c)\text{ a cap}}\{c+a\,d(x,u)\}.
$$

One direction uses Lipschitz continuity, the other uses the original infimum over witnesses. The definition of a cap avoids any subtraction of infinities.

For $T(z)=\sum_{P\in S}n_P B_P(z,z_P)$, take $G$ at least $\sum n_P\|z_P\|$. In AAC this is a local sum of Lipschitz bound $G$. AAC's subadditivity with the scale increased by $2G$ on the right gives (7) immediately on caps. No special relation between the references at different primes is needed. By the same argument with two separate scales, AAC's sorting law gives submodularity of $h-T$,

$$
(h-T)(x\wedge y)+(h-T)(x\vee y)\le(h-T)(x)+(h-T)(y).
\tag{11}
$$

The expression requires only finite input heights, and implies finite output heights. This is the form of the height clause in the elliptic RH manuscript, Definition 2.29(4). The admissible reference families have not been identified in general.

**A quantitative return to finite scales.** The following works for *any* regularization with the cap and recovery properties above, on a metric lattice for which sorting is nonexpanding in the product $\ell^2$ metric. Let $\partial T=T(x)+T(y)-T(x\wedge y)-T(x\vee y)$ and $\operatorname{Lip}(T)\le G$. Then (11) is equivalent to the following inequalities for all $a,b\ge0$,

$$
H_a(x\wedge y)+H_b(x\vee y)+\partial T
\le H_\Gamma(x)+H_\Gamma(y),\qquad
\Gamma=G+\sqrt{(a+G)^2+(b+G)^2}.
\tag{12}
$$

For the forward implication approximate $x,y$ by arbitrary capped $u,v$. Apply (11) to $u,v$. Transport the two sorted outputs to the desired points. The resulting errors are bounded by
$$
(a+G)d(x\wedge y,u\wedge v)+(b+G)d(x\vee y,u\vee v)
+G(d(x,u)+d(y,v)).
$$
Cauchy–Schwarz and sorting bound this by $\Gamma(d(x,u)+d(y,v))$. Infimize independently. For the reverse implication, cap both inputs and take the supremum of the first output with the second scale fixed, then of the second. In this direction *any* finite input scale rule works. This is why AAC's original rule suffices to start the proof.

Under the very same local-sum hypothesis this improves AAC's $a+b+3G$ to $\Gamma$, strictly when $(a+G)(b+G)>0$. For $a=b=1,G=0$ the sufficient scale drops from $2$ to $\sqrt2$. This improves a bound on **which height cutoff is sufficient**. It is not a speedup estimate. At $G=0$ the constant is sharp in the abstract class. In the Euclidean plane with coordinate order take $h(0)=0$ and $h=+\infty$ elsewhere. Then $H_a(x)=a\|x\|$ and (11) holds with $T=0$. Test $x=(-a,b),y=0$. The left side of (12) is $a^2+b^2$, forcing $\Gamma\ge\sqrt{a^2+b^2}$ if at least one is positive.

See [Envelope](lean/V87/Envelope.lean) and [Regularized](lean/V87/Regularized.lean). The sharpness example is a hand calculation.

**One correction in reading the guide.** Its sentence after (5.3) on p. 8 about $H-T$ works for subadditivity with enlarged scale. Nonnegativity and vanishing on information points cannot both carry over. Take a nonconstant uniform reading $x$ and $T(z)=n_P B_P(z,x)$. Then $H_a(x)=0$ while $T(x)=n_P\|x\|^2>0$. Thus $H_a(x)-T(x)<0$.

## 7 · An independent bound using a single direction

The gap estimate has a second check. Let $t_P\ge0$, $m=\sum n_Pt_P$, $T(y)=\sum n_PB_P(y,t_Px)$ and $\Lambda\ge2m\|x\|$. Then

$$
0\le T(y)-m\langle y,x\rangle
\le H_\Lambda(y)+\|y\|\sqrt{2mH_\Lambda(x)}.
\tag{13}
$$

The proof follows the scaling argument of AAC's `FiltrationCone.excess_le_add_sqrt`, now allowing independent real depths. The local sum has Lipschitz bound $\Lambda/2$, and $T(x)=m\|x\|^2$. Test subadditivity of the moved height at $a y,x$, with left scale zero. The upper bound
$T(ay\mathbin{\dot+}x)\le m(\|ay\mathbin{\dot+}x\|^2+\|x\|^2)/2$
and the cone norm formula leave
$$
a(T(y)-m\langle y,x\rangle-H_\Lambda(y))\le H_\Lambda(x)+ma^2\|y\|^2/2.
$$
Optimize over $a\ge0$. This proof never pulls $t_P$ out of the reference argument. If both heights vanish at all scales, (13) with a singleton gives exact agreement, including for all information points. See [Height](lean/V87/Height.lean). The zero-height reference case can also be compared with the product-array criterion (2.42) in the elliptic RH manuscript, pp. 94–96.

**What changes with more references?** If the augmented product inequality holds for *every* local reference in the completed CAT(0) target, one can test points toward the local midpoint as well. Put $D_P=d_{\rm loc}(R_x(t_P),R_y(t_P))$ and $L_P=\sqrt{2t_P^2(\|x\|^2+\|y\|^2)-D_P^2}$. The resulting estimate is
$$
\sum_P n_P(L_P-t_P\|x\mathbin{\dot+}y\|)^2/t_P\le4\mathcal D.
$$
To check it, let $m_P$ be the local midpoint, $M$ its distance to the origin and $N=t_P\|x\mathbin{\dot+}y\|$. Test the reference at fraction $u=1-N/L_P$ toward $m_P$, with $u=0$ if $L_P=0$. The finite Busemann bound and CAT comparison give a lower bound for $4t_Pg_P$ at that reference of $u[L_P^2+4(1-u)M^2-4NM]=(L_P-N)^2+u(1-u)(2M-L_P)^2$. Sum. [Midpoint](lean/V87/Midpoint.lean) checks this variant and [Specialization](lean/V87/Specialization.lean) gives an equivalence between exact distance at all depths and the corresponding subadditivity of signed Busemann functions for all references. The extra references are unnecessary for (8) and are not postulated for the AAC application there.

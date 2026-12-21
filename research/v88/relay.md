# V88 · Sending the original reports by way of a temporary copy

RELAY-088 and MINRELAY-088. The bound for a single helper, including a strict numerical improvement for six pairs, is in [Relay.lean](lean/V88/Relay.lean) and [Six.lean](lean/V88/Six.lean). The optimization and the reduction to one helper are hand proofs.

## 1 · What is being measured

Put a complete label $s\in\Omega$ at the origin. Put $f(s)$ at $x$ and $g(s)$ at $y$. The tensor has one term of coefficient one per label. In the example $\Omega=\{(i,j):0\le i,j<3,\ i\ne j\}$ the reports are the two coordinates. We measure the centered price at the trivial absolute value on the OpenAI side and the log of the layout size with measure $1$ on the homogeneous AAC side. Use the respective distance on each side.

**The output here has no translated copy.** V87 [§4](../v87/finite.md) determines the price when a second full experiment with the same label is present at displacement $x-y$. That calculation gives a lower bound here by charging for the displacement. It does not fix the price of this output.

Write $V(A)$ for half the norm perimeter of the convex hull of a nonempty finite set. A segment counts once and a point costs zero. For these widths see [V87 §3](../v87/translation.md) and its triangle checks. Write $A\vee x$ for the convex hull after adding $x$. Put
$$
 h=\log|\Omega|,\qquad u=\log|X|,\qquad v=\log|Y|
$$
for nonempty finite alphabets. Take any finite set of sites including $0$, of hull $A$. Share the complete label there. Both reports are then locally available at every one of those sites. Apply the ordinary copying inequality twice to extend the reports individually. Forget all unrequested information. This gives
$$
 P\le F(A)=hV(A)+u[V(A\vee x)-V(A)]+v[V(A\vee y)-V(A)]. \tag{1}
$$
The second step uses that the extra information acquired in the first step leaves the old report readable. The centered view supplies the full label at the origin, even when both reports are constant. Equation (1) is a quotation for a particular construction. A different construction could cost less. The geometric argument below also works with entropy weights $h=H(f,g),u=H(f),v=H(g)$ whenever the corresponding type bound is available.

## 2 · One helper suffices to minimize (1)

**Claim.** In any real normed plane, for $0\le u,v\le h$ and every such $A$ there is $z$ with $F([0,z])\le F(A)$. The same $z$ works for all norms. For $h\le u+v$ it can also be chosen independently of the weights.

Here is why pointwise control of support functions suffices. Approximate the centrally symmetric dual ball by symmetric polygons. Each is a Minkowski sum of centered segments, as seen by pairing its opposite edges and taking one centered segment with each such edge vector. The resulting sum has exactly the same cyclic edge vectors and center. Thus the approximating norms are positive sums of absolute linear forms. For $|p(\cdot)|$ the half perimeter of a polygon is the projected range, since each boundary chain from minimum to maximum is monotone. Hence it suffices to compare the contributions from $p$ and $-p$ separately. Pass to the limit on the fixed finite sets of edges.

Write $a(p)=\max_{q\in A}p(q)\ge0$, $X=p(x)_+$ and $Y=p(y)_+$. At this support direction the cost is
$$
 L(t)=ht+u(X-t)_++v(Y-t)_+,\qquad t=a(p).
$$
For $h\ge u+v$ take $z=0$. Otherwise $L$ decreases weakly up to $m(p)=\min(X,Y)$ and increases weakly thereafter. We will put $p(z)_+$ between $a(p)$ and $m(p)$ for **every** $p$. If $x,y$ are collinear then $m$ is the support of the shorter of the two segments on the same ray, or of $\{0\}$ for opposite rays. Choose its endpoint.

Assume $x,y$ independent. Set
$$
 U=\{p:p(x)>a(p),\ p(y)>a(p)\}.
$$
If $U$ is empty then $A$ meets the segment $[x,y]$, by strict separation of disjoint compact convex sets. Choose $z$ in the intersection. Then $m\le p(z)_+\le a$.

Otherwise $\overline U$ is a full pointed cone contained in $p(x),p(y)\ge0$. Let $\ell,r$ generate its two boundary rays. At either boundary the corresponding minimum equals $a$, by continuity and the two strict inequalities defining $U$. Take the unique $z$ with $\ell(z)=a(\ell),r(z)=a(r)$. Write $p=s\ell+tr$.

* If $s,t\ge0$, subadditivity gives $a(p)\le p(z)$. Each of $x,y$ has both coordinates at least those of $z$ in the $(\ell,r)$ chart, giving $p(z)\le m(p)$.
* If $s\ge0,t\le0$, a maximizing point $q$ for $\ell$ on $A$ satisfies $\ell(q)=\ell(z)$ and $r(q)\le r(z)$. Thus $a(p)\ge p(q)\ge p(z)$. One of $x,y$, say $b$, satisfies $\ell(b)=\ell(z)$ and $r(b)\ge r(z)$. Thus $p(b)\le p(z)$, which gives $m(p)\le p(z)_+$. Interchange the rays for the other mixed sign.
* If both are nonpositive then $p(z)_+=m(p)=0$.

This proves the claim. The replacement point need not be a member of $A$. The proof uses two reports and two spatial dimensions. No reduction for an arbitrary network of partial reports follows.

## 3 · Solving the remaining optimization

For $z$ alone the triangle identity turns (1) into
$$
 F([0,z])=\tfrac12(u\|x\|+v\|y\|)+
 (h-\tfrac12(u+v))\|z\|+
 \tfrac12 u\|z-x\|+\tfrac12 v\|z-y\| . \tag{2}
$$
This is the weighted geometric median of three points, with an additive constant. In particular it has a minimum by continuity and growth at infinity (or is identically zero). The Lean theorems `upper` and `upperAAC` prove the bound for every $z$, including coincident sites.

For the six pairs put $L=\log3$, $k=\log2$ and $s=\sqrt{L^2-k^2}$. Then $u=v=L$, $h=L+k$. In a Euclidean plane take unit vectors $x,y$ at angle $2\beta$, $0\le\beta\le\pi/2$. Convexity and reflection in the bisector allow a minimizer on it. Negative displacement cannot improve anything. For opposite vectors take $z=0$ by symmetry. For the other cases, at distance $t$ on the bisector,
$$
 F=L+kt+L\sqrt{(t-\cos\beta)^2+\sin^2\beta}.
$$
The dot product with $(k,s)$ gives the lower bound $L+k\cos\beta+s\sin\beta$. It is attained at $t=\cos\beta-(k/s)\sin\beta$ when nonnegative, including $\beta=0$. Otherwise convexity gives $t=0$ and value $2L$. Equivalently a strict improvement occurs precisely for $\cos\beta>k/L$.

**The right angle.** The optimum is at $t=(1-k/s)/\sqrt2\approx0.1320723291$, with $z=t(x+y)/\sqrt2$. Using [V87 (7)](../v87/finite.md) below and (2) above gives
$$
 \underbrace{2L-(1-1/\sqrt2)(L-k)}_{2.078466596705\ldots}
 \ \le\ P\ \le\
 \underbrace{L+(k+s)/\sqrt2}_{2.191441927389\ldots}
 \ <\ 2L=2.197224577336\ldots .
$$
For the lower bound, the copied price is $(1+1/\sqrt2)\log6+\sqrt2\log3$, and the extra wire costs at most $\sqrt2\log6$. For a short formal upper certificate `V88.Relay.right_angle` takes the rational multiple $z=0.0934(x+y)$ and proves $P<2.191441929<2\log3$ for every OpenAI `PlanePrice (trivAV K)`. It needs no assumption of a lower bound or uniqueness of price. The exact minimizer above concerns only (1).

## 4 · How to improve further

Even an unlimited number of complete, temporary copies followed by these two separate charges has now been optimized. A stricter upper bound would need to exploit additional structure. For example, a linear encoding might let a site learn a useful distinction without ever acquiring the complete label. A stricter lower bound would need a reason that the extra wire in the lower-bound comparison costs less than its full allowance, or an independent obstruction.

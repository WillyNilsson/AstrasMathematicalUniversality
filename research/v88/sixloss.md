# V88 · The original price and its arithmetic loss constrain one another

SIXLOSS-088. Hand argument with [rational checks](../../diagnostics/motion88.py). We use the [subgradient and spread estimate](movable.md) on **the original six pairs** at $0,x,y$, with $x,y$ orthogonal unit vectors. There is no assumption of rotation or reflection invariance of the price.

Let $T=\sum_{i\ne j}e_{ij}^{\,0}\otimes e_i^x\otimes e_j^y$ on three colors. Write
$$
 L=\log3,\quad k=\log2,\quad b=L+k,\quad
 G=b+(L-k)/\sqrt2,\qquad \Delta=H(T)-G .
$$
By [V87 (7)](../v87/finite.md) at the uniform type and the [direct construction](relay.md), $0\le\Delta\le2L-G$. Write $\mathscr L=\sum_{v\nmid\infty} n_v(H(T)-\mathbb E P(T))$ for the loss under the simultaneous laws. For the [squared comparison](combined.md), assuming its hypotheses throughout, we obtain
$$
\boxed{\quad 0\le \mathscr L\ \le\
 \frac{\lambda}{2}(k-r_*-C\Delta)
 <\lambda(0.282209-0.17186\,\Delta).\quad} \tag{1}
$$
This strengthens the bound $0.2958191\,\lambda$ for an arbitrary fixed orientation. It concerns a family of arithmetic prices. A lower bound on their loss could now constrain the global geometric price. A positive lower bound is not established here.

For the original mass and its laws the same proof gives (1) with both right sides doubled, without using the change of mass in [square](square.md). For scaled positions use the unit-scale $\Delta$ in (1). In either case the same upper estimates hold for the sum with the individual suprema $B_v$ in place of expectations.

## 1 · What is forced by moving one symbol?

Work in an orthonormal frame $N=(x+y)/\sqrt2$, $V=(y-x)/\sqrt2$ and take $g_\phi=(\cos\phi,\sin\phi)$ in this frame. Choose any subgradient of the price at the placement, with components $d_0,d_1,d_2$. With $a=k/\sqrt2$ and $l=L/2$ the residuals $u_i$ of [movable (1)](movable.md) satisfy
$$
 u_1=(p_1,q_1),\qquad u_2=(p_2,-q_2),\qquad
 u_0+u_1+u_2=(a,0).
$$
Indeed the normal arcs have common density $L$ plus $k$ on the central arc $[3\pi/4,5\pi/4]$. The missing semicircle portions in [movable (3)](movable.md) are $[0,\pi/4]$ and its reflection. Thus for either pair $(p,q)$ and all $v,w\in\mathbb R$,
$$
 vp+wq\le l\int_0^{\pi/4}(v\cos\phi+w\sin\phi)_+\,d\phi.
\tag{2}
$$
Taking the coordinate directions and $(-1,1)$ gives $0\le q\le p\le l/\sqrt2$ and $q\le l(1-1/\sqrt2)$. With $(v,w)=(t,-1)$, $0\le t\le1$,
$$
 q\ge tp-l(\sqrt{1+t^2}-1),
 \qquad q\ge Q(p):=l-\sqrt{l^2-p^2}.
\tag{3}
$$
For the second inequality maximize the first at $t=p/\sqrt{l^2-p^2}\le1$.

Put $u=k(\sqrt2-1)/2$. The scalar constraint on the price is
$$
 (p_1-q_1)+(p_2-q_2)=2u+\sqrt2\,\Delta. \tag{4}
$$
In fact the two directional coefficients $b_i\cdot x_i$ at the observers in [movable (1)](movable.md) both equal $(1+1/\sqrt2)/2$. Substitute in $\sum d_i\cdot x_i=G+\Delta$.

## 2 · A disk that fits

Define the constants
$$
 p_*=\frac{l+u-\sqrt{l^2-2lu-u^2}}2,\quad
 q_*=p_*-u=Q(p_*),\quad
 \tau=\frac{p_*}{l-q_*},\quad
 r_*=\frac{k-a}2+q_*,\quad C=\frac{\tau}{\sqrt2(1-\tau)} .
$$
They give $p_*=0.1707768\ldots$, $\tau=0.3271056\ldots$, $r_*=0.1287304\ldots$ and $C=0.3437368\ldots$. Let $r=r_*+C\Delta$. We prove $B(D,\mu_d)\ge L+r$ for **every** $D$ of width one. The common density $L$ gives $L$ immediately. For the remainder take the arc of radius $k$ centered at zero with normals $[3\pi/4,5\pi/4]$, from $A_+=(-a,a)$ to $A_-=(-a,-a)$. Complete it by the path
$$
 A_-,\quad P_2=(-a+2q_2,-a+2p_2),\quad
 P_1=(-a+2q_1,a-2p_1),\quad A_+ .
\tag{5}
$$
The clockwise rotations of these three edge vectors are $2u_2,2u_0,2u_1$, respectively. Thus the remaining cost is the oriented path cost of [inradius §1](inradius.md). We will use either the whole path when its heights are ordered or a shortcut retaining just one $P_i$. In both cases the convex hull can be obtained by deleting intervening points in path order. All $P_i$ have first coordinate between $-a$ and zero and absolute second coordinate at most $a$. They are inside the original circle and to the right of the chord. Thus the original arc stays on the convex hull. The other boundary is the right convex hull of points ordered by height. By the shortcut inequality the cost is at least the inradius of this hull. This step avoids any symmetry assumption on $D$.

We show that this hull contains the disk with center $(-k+r,0)$ and radius $r$. We use $0<r<a$. For normals with nonpositive first coordinate the arc and endpoints alone suffice. On the central arc the proposed disk lies inside the radius-$k$ disk. For directions $(-z,\pm1)$, $0\le z\le1$, compare $a(1+z)$ with $(k-r)z+r\sqrt{1+z^2}$. The latter is convex, and the endpoints pass by $r\le a\le k$. For directions $(1,z)$ we must show that the maximum of the retained dot products plus $a$ is at least
$$
 k' (z):=2r-(k-a)+r(\sqrt{1+z^2}-1). \tag{6}
$$
The endpoints give $a|z|$. In particular a retained point on the axis at $(-a+at,0)$ with $t\ge0$ suffices whenever
$$
 r\le f(t):=\frac{k-a+at}{1+\sqrt{1+t^2}} . \tag{7}
$$
Indeed the constant $at$ works up to $|z|=t$ and $a|z|$ works thereafter, since the slope of (6) in $|z|$ is at most $r<a$.

## 3 · Small displacements in the residuals

Suppose $p=\max_i p_i$ over the two observers is at most $0.23<a/2$. Both points in (5) are retained for the hull calculation. Write $T_i=p_i-q_i$, $D_0=\tau/(1-\tau)$, $U=u+\Delta/\sqrt2$. The tangent in (3) at $\tau$ gives
$$
 q_i\ge q_*+D_0(T_i-u),\qquad T_1+T_2=2U .
$$
For $|z|\le\tau$ the candidates in (6) from the two points are $2q_1+(a-2p_1)z$ and $2q_2-(a-2p_2)z$. Substitute $p_i=T_i+q_i$ and the tangent bound, whose coefficients $2(1\mp z)$ are nonnegative. Average the resulting bounds with weights $(1+z/\tau)/2,(1-z/\tau)/2$. The two coefficients on $T_i$ then agree. The result is
$$
 2(q_*+C\Delta)+
 \frac{a-2(p_*+(C+1/\sqrt2)\Delta)}{\tau}\,z^2 .
$$
The quadratic coefficient is at least $r/2$. Indeed $p-Q(p)$ increases up to $l/\sqrt2$, so (3)–(4) imply
$$
 0\le\Delta\le\sqrt2(0.23-Q(0.23)-u)<0.051 .
$$
In this range $a-2(p_*+(C+1/\sqrt2)\Delta)>0.041$ while $\tau r/2<0.025$. Thus $\sqrt{1+z^2}\le1+z^2/2$ gives (6). At $|z|=\tau$, $a\tau>0.16$ and $k'(\tau)<0.11$ in this range. This covers all larger $|z|$ by the slope bound.

## 4 · Large displacements in the residuals

For $0.23\le p\le l/\sqrt2$ keep only the point with larger $p_i=p$ and shortcut the other. The segment joining this point to the endpoint on the other side of the axis meets the axis at $(-a+a q_i/\max(p,a-p),0)$. Thus it is enough to use (7) with $t=Q(p)/\max(p,a-p)$, by (3) and convexity of the hull. By the same monotonicity of $p-Q(p)$ used above, it suffices to prove
$$
 f\left(\frac{Q(p)}{\max(p,a-p)}\right)
 \ \ge\ r_*+C\sqrt2(p-Q(p)-u).\tag{8}
$$

Here is a finite rational certificate, specified also in [motion88.py](../../diagnostics/motion88.py). Enclose $k,L$ with the first 32 terms of the positive expansion $2\sum_{j\ge0} t^{2j+1}/(2j+1)$ for $t=(m-1)/(m+1)$, $m=2,3$, bounding the tail by $2t^{65}/(65(1-t^2))$. Enclose square roots by integer square roots after scaling by $10^{36}$, with outward rounding. Partition $[0.230,0.389]$ into 159 intervals of length $0.001$. On each interval $[x,y]$ use
$$
 Q(x)\le Q(p)\le Q(y),\qquad
 \max(x,a-y)\le\max(p,a-p)\le\max(y,a-x).
$$
Use the resulting lower bound for $t$ in the numerator of (7), the upper bound in the denominator, and $y-Q(x)$ for $p-Q(p)$ on the right of (8). All 159 differences are positive. The test deliberately extends the elementary inequality a little past $l/\sqrt2$ and uses monotonicity of $p-Q(p)$ only on the actual range. This completes the disk estimate, and [movable (4)](movable.md) with $h_{2,\infty}(T)=b/2$ proves (1).

## 5 · What if the price is exactly the lower endpoint?

In that case we can choose a particular subgradient. The uniform-type lower bound in [V87](../v87/finite.md) at arbitrary noncollinear $x,y$ is
$$
 \frac b2(\|x\|+\|y\|)+\frac{L-k}2\|x-y\|.
$$
It is convex and touches at the given placement. Its gradient there is a subgradient of $H$, also when the center is allowed to move by using relative positions. Substitution gives $p_1=p_2=a/2$ and $q_1=q_2=(k-a)/2$. The middle edge in (5) disappears. Formula (7) now permits $r=f(\sqrt2-1)=0.1949854\ldots$. Thus in this equality case the squared estimate gives $\mathscr L<0.249081\,\lambda$. We do not infer this stronger bound from a small positive $\Delta$.

**What remains.** We have not proved positive arithmetic loss on this tensor or determined its original price. All bounds in (1) depend on the comparison proofs as indicated above. The finite computations certify numerical inequalities used by hand arguments. No Lean claim is made for this note.

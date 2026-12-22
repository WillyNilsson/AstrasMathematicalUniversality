# V88 · One loss at the residue field forces a uniform gap at every rate

[Two-wire theorem](wire.md) · [Proof of the estimate](wireproof.md) · [Earlier existence criterion](anchors.md) · [Ground conventions](bidirectional.md)

**Status.** Hand theorem for review. The purely metric bound and its scalar inverse are [checked in Lean](wirechecks.md). This result concerns one specified homogeneous geometric log functional $H$ on a number field $K$ and one nontrivial finite place $v$. No global arithmetic inequality is assumed.

## 1 · Two deficits

Put $D(q)$ at $\pm e_1,\pm e_2$ with alphabet $q\ge2$ on each of two independent wires. For any lift $U$ over $K$ congruent to $D(q)$ at $v$ write $N_v(U-D(q))<1$, using maximum entry norm. Its geometric value lies in $[0,4\log q]$ by projection and the four-wire construction at the origin. Put
$$
 \Delta=\sup_{q,U}\left(4-\frac{H(U)}{\log q}\right),\qquad
 e(t)=4-\frac{p_{v,t}(D(2))}{\log 2}\quad(t>0).
$$
Here $p$ is the [regularized decomposition bound](minorants.md) **before** imposing equality on shared labels. It maximizes over a class that can depend on $t$. At $t>0$ these deficits satisfy
$$
 \boxed{G_1(\Delta)\le e(t)\le\Delta,\qquad
        \lim_{t\to\infty} e(t)=\Delta.}
\tag{74}
$$
In particular at *any* positive rate,
$$
 \Delta\le e(t)+2\sqrt{2e(t)/3}.
\tag{75}
$$
Thus a quantitative lower bound on a single optimized binary value bounds the deficit of **every** lift, uniformly in the alphabet. With $\Delta=0$ the lift conclusion is [Eto's (Ex)][ex] for $\mathbb Q$ at 2. Establishing $\Delta=0$ for arbitrary such $H$ is still open here.

## 2 · Proof

Every additive minorant prices a wire of alphabet $q$ at its binary distance times $\log q$. This follows by sandwiching powers of $q$ between successive powers of two. By [minorants (3)](minorants.md) the ratio $p_{v,t}(D(q))/\log q$ is consequently independent of $q$.

In any decomposition of $D(q)^m$ discard the terms of norm below one. The sum of the remaining terms reduces to $D(q^m)$ after the natural relabelling. Its geometric value is at least $(4-\Delta)m\log q$. Its value is bounded above by the soft sum of the retained geometric values. Their scalar corrections $t\log N_v$ are nonnegative. Taking the infimum over decompositions and the power limit gives $e(t)\le\Delta$.

Conversely for any fixed lift $U$ decompose $D(q)=U+(D(q)-U)$. If the second term is nonzero its corrected cost tends to $-\infty$ as $t\to\infty$, while $N_v(U)=1$. The soft sum tends to $H(U)$. The one-term case is immediate. Taking the supremum of the resulting lower bounds on $\liminf e(t)$ proves the large-rate limit. Monotonicity in $t$ is unnecessary.

Fix $t>0$ and take a maximizing minorant $P$ for $D(2)$. Its binary wire distances form a pseudometric bounded by Euclidean distance. For **every** centre $a$ and scale $r>0$ the functional
$$
 T\longmapsto r^{-1}P(T;a+r\,\cdot)
$$
belongs to the class of minorants at rate $t/r$. Indeed $H$ is homogeneous and translation invariant, the common width scales by $r$ and the scalar rule rescales. This does not require $P$ itself to be homogeneous or translation invariant. For the loss of this metric in [the proof](wireproof.md) we obtain
$$
 L(r,a)\ \ge\ r e(t/r).
$$
For each $0<y<\Delta$ the large-rate limit gives $L(r,a)\ge yr$ for all sufficiently small $r$, uniformly in $a$. Equation (73) at $R=1$ gives $e(t)=L(1,0)\ge G_1(\Delta)$. The case $\Delta=0$ is immediate. Solving this inequality yields (75).

## 3 · Why the zero-rate boundary is informative

Set $p_{v,0}=H$ on nonzero tensors by the uncorrected decomposition and ordinary sum law. Then **continuity from the right on just $D(2)$**, even along a single sequence, is equivalent to $\Delta=0$. This in turn is equivalent to existence of a normalized price at every positive rate by [anchors](anchors.md). A positive $\Delta$ forces an actual jump. For the finite-place residual in [reverse (4)](reverse.md), [the derivative formula](pinderivative.md) now gives
$$
 c_v(D(2))=
 \begin{cases}
 0&\text{if }\Delta=0,\\
 -\infty&\text{if }\Delta>0.
 \end{cases}
$$
The second conclusion is already on the **original binary tensor**. It needs no added labels. At the trivial absolute value $p=H$ and there is no nontrivial reduction test here.

The uniform gap suggests a direct question for integral arrays. Can any one bad reduction be converted constructively into bad lifts of very high precision, retaining a specified geometric loss per letter? The analytic bound alone does not list the coefficients of such an array.

[ex]: https://hexagonmath.org/pdf/2612.04265v2#page=38

# V88 · A direct sum tells averaging from optimization

[Earlier test by multiplying both sides](stable.md) · [Recovery from the gap alone](gaplaw.md) · [Formal scope and controls](gapchecks.md)

**Hand theorem with mathematical components in Lean.** A price on a direct sum is a smooth version of taking the larger price. Averaging this operation can only move the reported value **up** relative to combining the two averages. Optimizing each input separately can only move the value **down** on the joint test. In the first case the size of the difference determines how much the chosen price varies. In the second it can certify that a single optimizer cannot serve both inputs.

## 1 · One signed quantity

Use a fixed place and a fixed finite set $S$ of positions. Group repeated indices at a point. Pad the inputs with trivial indices as needed. For the common normalized direct-sum width $b>0$ put
$$
 L_b(x,y)=b\log(e^{x/b}+e^{y/b}),\qquad
 J_Q(T,Z)=Q(T\oplus_S Z)-L_b(Q(T),Q(Z)).
\tag{32}
$$
In the finite case $b=w(S)$, half the perimeter. At infinity use $b=w(S)+\lambda/2$. All inputs are nonzero. We use **local log values**. Global product margins do not themselves obey this sum law.

| What $Q$ reports | Sign of $J_Q$ | Equality |
|---|---|---|
| An individual normalized price | Zero | On every pair |
| The mean under a law on normalized prices | Nonnegative | The difference $P(T)-P(Z)$ is constant almost surely |
| The maximum over a compact nonempty class of normalized prices | Nonpositive | Some one price maximizes both $T$ and $Z$ |
| The finite unpinned AAC value $F=p_{v,\lambda}$ | Nonpositive | Some one unpinned minorant maximizes both and has the full width on $S$ |

All widths and rates on a row are fixed. Ground evaluations are bounded by projection and the stated upper bounds in [the local comparison](minorants.md) and [the adelic set-up](reconstruction.md). In the last row use [minorants (3) and (4)](minorants.md), so a maximizing minorant $P$ has its own label width $b_P(S)\le b$. At width zero take the maximum.

**Proof.** Write $L_b(x,y)=y+b\log(1+\exp((x-y)/b))$. Strict convexity of the one-variable function gives the mean result with its exact equality case. For a maximum, take a price attaining it on the direct sum. Its output is at most $L_b(P(T),P(Z))$, which is at most $L_b(Q(T),Q(Z))$. At positive width this is strictly increasing in both arguments. It is also strictly increasing in the width for finite arguments, including comparison to width zero. For $b>0$ the derivative with respect to width is the binary entropy of the two exponential weights. This proves both optimality conditions, and their converses follow by testing the simultaneous maximizer.

## 2 · Two criteria using only binary sums

Keep the finite conventions of [the preceding criterion](stable.md). The following tests do not require a separate measurement of any product defect.

* The unpinned value agrees on every input with the maximum $B$ of normalized whole-plane prices, with this class nonempty, **if and only if** $J_F(T,W)=0$ for every $T$ and each of the binary axis wires $W$ at positive integer radii, on the union of their sites.
* A **single** normalized price achieves $F$ everywhere **if and only if** $J_F(T,Z)=0$ for every pair on a common positive-width support. It is enough to use their union padded by a dummy site if necessary.

For the forward implication in the first assertion take a normalized maximizer on $T$. On $W$ it already attains $H(W)=F(W)$ by the [two-site calculation](padding.md). Its direct-sum value gives equality. Conversely the maximizing minorant from the last row of the table is additive on products. Thus $F(TW)\ge F(T)+F(W)$, with the reverse inequality by subadditivity. Apply [the two-axis proof](stableproof.md). The same argument for all pairs gives product additivity and the simultaneous maximizer by [stableproof §4](stableproof.md). For a single normalized price equality is its sum law. Neither assertion decides that all homogeneous arithmetic geometries satisfy these tests.

There is a useful diagnostic with just a unit as second summand. A genuinely random value at $T$ gives $J_Q(T,1)>0$ for a mean. A normalized maximum always gives zero on this test, since every price agrees on the unit. This one test alone cannot check whether a normalized maximum comes from a single price.

## 3 · A quantitative link to the missing product law

For either kind of maximum let
$$
 \Delta=Q(T)+Q(Z)-Q(TZ),\quad
 \tau=e^{-\Delta/b},\quad s=e^{J_Q/b},\quad
 a=\frac{e^{Q(T)/b}}{e^{Q(T)/b}+e^{Q(Z)/b}}.
$$
Write $x=e^{(P(T)-Q(T))/b}$ and $y=e^{(P(Z)-Q(Z))/b}$ for a maximizer on the sum. Then $0<x,y\le1$, $xy\le\tau$ and $s\le ax+(1-a)y$. Since $(1-x)(1-y)\ge0$,
$$
 1-s\ge\min(a,1-a)(1-\tau).
\tag{33}
$$
This remains true after separate scalar shifts of the inputs, with $a$ recomputed and $\Delta$ unchanged.

For a maximum **over normalized prices**, form the balanced reading $s_*$ by taking positive integer multiplicities of the two summands so their total exponential weights become asymptotically equal. This uses the discrepancy with the predicted log sum of **all** the copies. Equivalently
$$
 s_*=\max_P\frac{e^{(P(T)-Q(T))/b}+e^{(P(Z)-Q(Z))/b}}{2}.
$$
Continuity in the two weights is uniform since the displayed exponentials lie in $[0,1]$. At a maximizer on the product their product equals $\tau$. The arithmetic-geometric mean inequality and (33) give
$$
 \boxed{2s_*-1\le\tau\le s_*^2},\qquad
 0\le 2(1-s_*)-(1-\tau)\le(1-s_*)^2.
\tag{34}
$$
Thus the balanced sum measures the normalized product defect up to an explicit quadratic remainder near equality. The lower bound on $s_*$ uses the **same width** for every price. An unpinned minorant can have a smaller width. We only use (33) unconditionally for the unpinned case.

The mean result has a stronger inverse. [The next note](gaplaw.md) recovers a whole nonconstant law from numerical gaps even if the means used to form them are subsequently discarded.

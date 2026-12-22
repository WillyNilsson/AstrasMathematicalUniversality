# V88 · What the zero-rate boundary measures

[Quadratic precision](deep.md) · [One-place deficits](wirelift.md) · [Decomposition bound](minorants.md)

**Status.** Hand theorem under the hypotheses of [the one-place comparison](wirelift.md). The coefficient heights below are unrestricted unless explicitly stated. Use $N=N_v$, $T=D(2)$, $\ell=\log2$, $w=2\sqrt2$ and $H(T)=4\ell$.

## 1 · A pair of elementary inequalities

For $b>0$ define
$$
 d_n(b)=\sup\left\{4-\frac{H(V)}{n\ell}:
         N(T^{\otimes n}-V)\le e^{-bn\ell}\right\},
 \qquad d_-(b)=\liminf_n d_n(b),\qquad d_+(b)=\limsup_n d_n(b).
$$
Use $K$-arrays. They are $v$-integral of norm one by the congruence. Restriction to global integral coefficients gives the same supremum. Clear other denominators by a multiplier congruent to one at the prescribed precision. The quantities decrease weakly with $b$ and lie in $[0,\Delta]$.

With $e(t)=4-p_{v,t}(T)/\ell$ for $t>0$, we have
$$
 \boxed{\min(d_+(b),tb)\le e(t)\le d_-(b)+tb.}
\tag{81}
$$
For the first inequality use $T^{\otimes n}=V+(T^{\otimes n}-V)$. Any nonzero difference has geometric cost at most $4n\ell$ by the four incident wires, and scalar correction at most $-tbn\ell$. The first term has no correction. The soft maximum costs at most $w\log2$ extra. Divide by $n\ell$ and take a subsequence realizing the upper limit.

For the other direction, at every sufficiently large $n$ take a [short decomposition](minorants.md) of $T^{\otimes n}$ with subexponentially many terms and maximum corrected cost at most $n(p_{v,t}(T)+\epsilon)$. Sum the terms of log norm **strictly above** $-bn\ell$ into $V$. The discarded sum has norm at most $e^{-bn\ell}$ by ultrametricity. Each retained term has geometric cost at most $n(p_{v,t}(T)+\epsilon+tb\ell)$, even if some individual terms have denominators. Summing adds $o(n)$. Divide by $n\ell$, take the lower limit in $n$ and send $\epsilon$ to zero.

## 2 · Two endpoints

Define $d_\infty^\pm=\lim_{b\to\infty}d_\pm(b)$. Keeping $t>0$ fixed and increasing $b$ in the first half of (81) gives $d_\infty^+\le e(t)$. Keeping $b$ fixed and decreasing $t$ in the other half gives $\limsup_{t\downarrow0}e(t)\le d_-(b)$. Hence
$$
 \boxed{
 d_\infty^- = d_\infty^+ =: d_\infty
 = \lim_{t\downarrow0} e(t) = \inf_{t>0} e(t).
 }
\tag{82}
$$
No monotonicity of $e$ or exchange of the two limits has been assumed. In particular for every $c<d_\infty$ and each fixed precision per copy, lifts of loss above $c$ exist at every sufficiently large size. A diagonal choice can make precision per copy tend to infinity.

Together with [the large-rate computation](wirelift.md) and [the explicit construction](deep.md), this gives
$$
 G_1(\Delta)\ \le\ d_{\mathrm{quad}}\ \le\ d_\infty
 \ \le\ \Delta=\lim_{t\to\infty}e(t),
$$
where $d_{\mathrm{quad}}$ is the supremum of zero and the losses $c$ realizable in (76) with some fixed positive $\kappa,C$. For the middle inequality, quadratic ideal order gives arbitrarily large fixed $b$ since $-\log|\pi|_v=\log p/e_v>0$ for an element of order one. For the left inequality, take a sequence of initial lifts approaching the supremum $\Delta$ and use continuity of $G_1$.

All three deficits thus vanish together. **Equality of their positive values remains open here.** The point of the construction is that it gives a lower bound with controlled height and a specified growth rate. Equation (82) alone supplies neither of those controls.

# V88 · Two tangents and an integer product

[Statement](frequency.md) · [Common choices](frequencyjoint.md) · [Checks](frequencychecks.md)

## 1 · Passing to the limit at a fixed rule

By integral dominance and [spatial convexity](anchors.md), $d_P(X;r)$ is nonnegative, concave in $r>0$ and hence nondecreasing. A negative secant slope would eventually force negative values. Dependence on $P$ at fixed $r$ is continuous in the pointwise topology.

For the expression in [the statement](frequency.md) let $\Phi$ denote numerical evaluation at the input log prices, and $C_f(u)$ the charge with weights computed at $f$, as in [the previous proof](stabilityproof.md). The latter is linear and nonnegative on nonnegative arguments. Every internal sum has positive width. Thus $C_g(u)$ is continuous in $g$ for a fixed finite $u$. Put $d_i(r)=d_P(X_i;r)$ and $f_i=H(X_i)$. Using the exact local sum law at width $rw$ gives
$$
 d_P(X;r)=r\big(\Phi(f)-\Phi(f-d(r)/r)\big)
             \ \le\ C_f(d(r)).
$$
The inequality is the tangent at $f$. In reverse, fix $R>0$ and let $r\ge R$. By monotonicity of $\Phi$ and $d_i$, and the tangent at $f-d(R)/r$,
$$
 d_P(X;r)\ge r\big(\Phi(f)-\Phi(f-d(R)/r)\big)
          \ge C_{f-d(R)/r}(d(R)).
$$
First send $r$ to infinity. The lower bound tends to $C_f(d(R))$. Then send $R$ to infinity. This proves
$$
 D_P(X)=\sum_{i:a_i>0}a_i D_P(X_i)
$$
even if some leaf losses diverge. We never differentiate an unbounded leaf loss. No interchange between $r$ and an optimizing choice has been used.

## 2 · Selection at the limiting value

For a fixed real $C$, the sets $\{P:d_P(X;r)\le C\}$ are closed in $\mathcal P$ and decrease with $r$. If each is nonempty then their intersection is nonempty by compactness. This proves
$$
 D(X)\le C\quad\Longleftrightarrow\quad
 \exists P\in\mathcal P,\quad D_P(X)\le C.
$$
Apply this at the optimal bound if finite. If it is infinite all choices have infinite loss there. This is (46). In particular no uniqueness, convexity of the **family**, or probabilistic mixing is required.

## 3 · Passing to products

All leaf charges are nonnegative on the given integral representatives. On each positive weight,
$$
 na_i\le\lceil na_i\rceil\le(n+A)a_i .
$$
For each $P$, product additivity and §1 therefore sandwich $D_P(T_n)$ between $nD_P(X)$ and $(n+A)D_P(X)$. Minimize. The upper bound can use a minimizer at $X$ for every $n$. This proves (47).

In terms of finite thresholds, $D(X)\le C$ if and only if $D(T_n)\le(n+A)C$ for arbitrarily large $n$. For the reverse it is enough that at each such $n$, at each finite radius, **some** choice meets the bound there. The [Lean proof](lean/V88/WeightCut.lean) fixes the radius and minimizes the original loss at that radius. A strict excess above $C$ persists after multiplying by $n$ and eventually exceeds the rounding allowance $AC$. This gives the reverse without requiring a boundedness hypothesis on the losses.

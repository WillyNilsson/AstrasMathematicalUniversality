# V88 · From product tests to an arithmetic bound for expressions

[One-prime result](stability.md) · [Weights](stabilityproof.md) · [Checks and handoff](stabilitychecks.md)

## 1 · What is assumed

Here $H$ is one **given homogeneous** ordinary plane flat over a number field. Use the notation of [bidirectional §1](bidirectional.md) and its condition 5, with the log absolute sum at the infinite places, or the Frobenius version when available. Thus the finite-place prices have the prescribed widths, and for each nonzero integral $T$ in the test, every finite set of places $V$ and all individual rates $\lambda_v>0$,
$$
 \sum_{v\in V} n_v\,\frac{H(T)-B_{v,\lambda_v}(T)}{\lambda_v}
                  \le h(T) .
$$
Here $n_v$ are the relative local degrees, $B$ denotes the pointwise maximum of local prices dominated by $H+\lambda_v\log N_v$, and $h$ is the weighted sum of logs of the specified infinite norms. We need this only on **products of the leaves**. Such $h$ is additive on those products. No single price is assumed to attain all the maxima. The estimate itself is an extra assumption, available under the hypotheses discussed in [the earlier comparison](bidirectional.md).

Take any expression $X$ on nonzero integral leaves $X_i$ as in [stability](stability.md), with products and direct sums. A leaf need no longer have finite-place norm exactly one. Use $f_i=H(X_i)$, $d_i=h(X_i)$ and $D=C_f(d)$, the weighted charge of [the proof](stabilityproof.md). This is nonnegative. Let $s=H(X)$ and $w$ be the final width. For each $v\in V$ allow a **different** array $Y_v$ over the field with $N_v(X-Y_v)\le e^{-b_v}$ for $b_v>0$. Set $B=\sum_v n_v b_v>0$ and $u=\max_v H(Y_v)$, using $-\infty$ at zero.

**Claim.** For every real $r>0$,
$$
 s-D/r\ \le\ L_w\big(u,L_w(s,u)-B/r\big) . \tag{43}
$$
In particular whenever $D<B$ and $w>0$,
$$
 \exp((u-s)/w)\ \ge\
 \sup_{z>1}\frac{z^{-D/B}-z^{-1}}{1+z^{-1}}
 \ \ge\ \frac{1-D/B}{1+e}. \tag{44}
$$
The second bound takes $z=e$ and uses $e^x\ge1+x$. For $D=0$ take $z\to\infty$ for $u\ge s$. At width zero (43) also forces $u\ge s$ when $D<B$. In (44) take $z=\exp(B/(rw))$ and exponentiate (43).

Consequently if $w\le W$, $D\le An$ and $B\ge cn$ with fixed $c>A\ge0$, the loss is bounded independently of $n$, format and number of places. A product of powers of a single leaf recovers the critical log-height scale. One can sometimes save substantially on a direct sum. The exact stronger one-shot factor of [retention](retention.md) for a single tensor uses its original height budget. Equation (44) has a different coefficient and uses the expression budget.

## 2 · Why products suffice

Fix $r$. Choose $\lambda_v=B/(r b_v)$. For every $v$ and every associated price write $p_i=P(X_i)$. Then $p_i\le f_i$ by integrality. The value on $X$ is $\Phi(p)$ and (41) holds with penalty $B/r$, replacing $J$ by $H$. This follows from the same two sum estimates since each $Y_v$ has $N_v(Y_v)\le1$. Use any real upper bound for $u$ if all approximants vanish, then send it down to $-\infty$.

Set $g_i=f_i-d_i/r$. For every list of nonnegative integer multiplicities $m_i$ some place and some price in this family satisfy
$$
 \sum_i m_i(g_i-p_i)\le0. \tag{45}
$$
Indeed, test $T=\bigotimes_i X_i^{m_i}$, choose a maximizing price separately at each place for this product and use $\sum_v n_v/\lambda_v=r$. At least one choice has loss at most $h(T)/r$. A product with no factors requires only a nonempty family.

Claim that $\Phi(g)$ is at most every common upper bound for $\Phi(p)$. Use the tangent weights $a_i$ of the tree at **$g$**. For integers $k\ge1$ put $m_i=\lceil k a_i\rceil$ in (45). Since $g_i-p_i\ge-d_i/r$, the selected price satisfies
$$
 k\big(\Phi(g)-\Phi(p)\big)\le\sum_i k a_i(g_i-p_i)
                  \le\sum_i d_i/r.
$$
Send $k$ to infinity for this fixed finite expression. Finally use (40) at **$f$** to get $s-\Phi(g)\le D/r$. This proves (43). The two sets of weights serve different purposes.

## 3 · Boundary examples

* On two sites at distance one take $X=\operatorname{diag}(1,p^m,\ldots,p^m)$ of size $N$, with rational prime $p$. Use the expression made of scalar blocks with two one-dimensional slots. Take the approximation $Y=\operatorname{diag}(1,0,\ldots,0)$ and $B=m\log p$. Then $D=(1-1/N)B$ since every ordinary child price is zero. The price loss equals $\log N$. Hence the bound in (44) is sharp up to an additive constant in the price for this family. No fixed fraction smaller than one of the budget $D$ can replace it uniformly in a claim of bounded loss. For $N$ exponential in $m$ the loss is linear in $m$.
* If just one of the $N$ entries is $p^m$ and the others are one, the charge is $B/N$. The raw height is at least $B$. The same single congruence can now control the price to bounded loss using (44). These examples use positive width and scalar **blocks** within the demand.
* Separate best leaf readings alone would be insufficient. For two leaves, loss vectors $(0,2)$ and $(2,0)$ give individual minima zero and joint minimum 2 on their product. Bound (45) at the product is the step that rules out this misuse of separate optima.

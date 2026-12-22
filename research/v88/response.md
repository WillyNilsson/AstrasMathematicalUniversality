# V88 · Quantitative recovery and a direct test of a joint event

**Status.** Hand refinements of [the reconstruction theorem](reconstruction.md). We give both a first-moment bound and a second proof that avoids solving a moment problem. The latter tests whether **any** of several values of the same sample exceeds its threshold. Neither argument asserts numerical access to the margins.

## 1 · A finite error bound

Use the notation of (4) there. Write $I$ for the places over $p$ and infinity. Take any bounds $X_u\le B_u$ on $I$. If $T$ has $d$ entries one may take
$$
 B_u=d^{G/b_u} N_u(T)^{\lambda/b_u}.
$$
Indeed $H(T)\le G\log d$ by restriction from a shared label and $P_u(T)\le H(T)+\lambda\log N_u(T)$ by domination.

Suppose two margins are known within $\xi$ each and $\widehat\Delta$ is their difference. For any $a\ne0$, finite or infinite target $v\in I$, we have
$$
 \left|\frac{\widehat\Delta}{n_v b_v(1-r_v)z_v}-M_v(T)\right|
 \le \frac{1+r_v}{2}z_v B_v^2+
 \frac{2\xi+\sum_{u\in I\setminus\{v\}}n_u b_u|1-r_u|z_u B_u}
 {n_v b_v|1-r_v|z_v}.
\tag{8}
$$
Integrate $y/(1+s y)$ from $r$ to $1$, with $y\ge0$. This gives $\log(1+y)-\log(1+r y)$. Its magnitude is at most $|1-r|y$ and replacing the integrand by $y$ makes an error at most $|1-r|(1+r)y^2/2$. Apply the second estimate at $v$ and the first at the other places.

For example, over $\mathbb Q$ write $b=G+\lambda/2$. To target $p$ use
$$
 a=\frac{p^k}{1+p^{k+M}},\qquad M=\left\lceil 2k b/G\right\rceil .
$$
Then $z_p=p^{-k\lambda/G}$ and $z_\infty\le z_p^2$. To target infinity use $a=p^{2k}/(1+p^{3k})$. Here $z_\infty\to0$ and $z_p\le 2^{2\lambda/b}z_\infty^2\le16z_\infty^2$. Weak approximation supplies the analogous separation over $K$. With exact margins the error tends to zero. A fixed absolute noise floor is amplified when dividing by a very small $z_v$.

## 2 · Recover a joint event without taking a derivative

There is a different normalization which never divides by a small number depending on $a$. Set
$$
 f_r(y)=\frac{\log(1+y)-\log(1+r y)}{-\log r},\qquad r>0,\quad r\ne1.
$$
This is the average of $e^s y/(1+e^s y)$ between $0$ and $\log r$. Consequently
$$
 0\le f_r(y)\le\min(1,\max(1,r)y),\qquad
 1-f_r(y)\le\frac{1}{1+\min(1,r)y}.
\tag{9}
$$
Define $C_v(a,T)=\Delta_p(a,T)/(-n_v\lambda\log|p|_v)$. The contribution at $v$ is exactly $\mathbb E f_{r_v}(z_v X_v)$. The absolute error from the other places is bounded by
$$
 E=\sum_{u\in I\setminus\{v\}}\frac{n_u}{n_v}
    \min(1,\max(1,r_u)z_u B_u).
\tag{10}
$$
Here $|\log|p|_u|=\log p$ at every place of $I$. Both signs occur. An error $\xi$ in each of the two margins adds at most $2\xi/(n_v\lambda\log p)$ to (10).

Fix $d$ nonzero tensors $T_i$ over $K$, padded to the same positive-width support, and thresholds $c_i\in\mathbb R$. Write $b=b_v$ and $Z=\max_i(P_v(T_i)-c_i)$. For an integer $k\ge1$ choose $a$ so that
$$
 z_v\ \le\ \min_i\exp(-(kc_i+\sqrt k)/b)
$$
and set
$$
 m_i=\left\lceil z_v^{-1}\exp(-(kc_i+\sqrt k)/b)\right\rceil,\qquad
 W_k=\bigoplus_i\bigoplus_{j=1}^{m_i} T_i^k .
$$
At a finite target prescribe the valuation of $a$ first. At infinity prescribe a short nonempty interval of possible absolute values away from zero below the bound. There are finitely many possible lists of multiplicities for this $k$. Take upper bounds at the other places for **every** resulting $W_k$ before using weak approximation to choose $a$ there. Thus one may also require (10) to be at most $1/k$ with $T=W_k$. This order of choice avoids circularity.

The exact direct-sum and product rules give, pointwise in the price sample,
$$
 e^{(kZ-\sqrt k)/b}
 \ \le\ z_v \exp(P_v(W_k)/b)
 \ \le\ 2d\,e^{(kZ-\sqrt k)/b}.
$$
For any $\epsilon>0$, (9) yields
$$
 \Pr(Z\ge\epsilon)-\frac{e^{(\sqrt k-k\epsilon)/b}}{\min(1,r_v)}-E
 \ \le\ C_v(a,W_k)\ \le\
 \Pr(Z>0)+2d\max(1,r_v)e^{-\sqrt k/b}+E.
\tag{11}
$$
In particular the limit with $E\to0$ is $\Pr(Z>0)$, including when there is an atom at zero. The $\sqrt k$ shift puts all ties on the desired side. Subtracting from one recovers the joint cumulative distribution at **every** threshold vector. This is a second proof of recovery of each entire local law. It uses no polynomial density for the finite-dimensional step, and the error from the two input measurements stays bounded by the same multiple of $\xi$ for every $k$. Tensor formats and precision in the scalar approximation may grow without bound.

## 3 · Why correlations matter

Two hypothetical lists of pairs of positive numbers, with equal probability on each row,
$$
 ((1,1),(2,2)),\qquad ((1,2),(2,1)),
$$
have identical one-coordinate distributions. The expected products are $5/2$ and $2$. The probabilities of both coordinates being at most $3/2$ are $1/2$ and $0$. Formula (6) of [reconstruction](reconstruction.md) and (11) here detect the two different features. This is a probability control only. We do not assert these arrays of values arise from admissible tensor prices.

The [exact diagnostic](../../diagnostics/response88.py) uses the forced direct-sum values on rational diagonal matrices at $G=1,\lambda=2$. It also checks the event bounds on finite lists of positive numbers. These computations test the algebra of the formulas independently of the existence and reconstruction theorems.

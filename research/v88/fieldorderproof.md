# V88 · The cost of the missing trace factor

[Statement](fieldorder.md) · [One choice](fieldchoice.md) · [Checks](fieldorderchecks.md)

## 1 · What is visible downstairs

We use ordinary extension [as in rigidity §5](rigidity.md) and the [trace argument](ascent.md) from [Rodgers R2 §4][r4]. Fix one extension $p$ of the ground flat $P$. The matrix $(\sigma e_j)_{j,\sigma}$ is invertible by separability. Applying it on the additional basis coordinate at each site to the direct sum of the $\sigma U$ gives $E(U)$ over $L$. Hence
$$
 P(E(U))=W\log\sum_{\sigma}\exp(p(\sigma U)/W).
 \tag{18}
$$
This is exact at the trivial absolute value. In particular
$$
 \lim_{n\to\infty} P(E(U^n))/n=\max_\sigma p(\sigma U).
$$
All extensions are conjugates as functions on all placed tensors by the separating product argument in [ascent §2](ascent.md). Constant placements have value zero on nonzero tensors and can be omitted.

Put $p_i=p(iX)$, $M=\sum_i p_i$. The conjugates of the complete product all cost $M$ by product additivity and reordering. The $i$-conjugate of the incomplete one costs $M-p_i$. Therefore
$$
 P(A_X)=M+W\log d,\qquad
 P(B_X)=M+W\log\sum_i e^{-p_i/W},\qquad
 J_P(X)=-W\log\left(\frac1d\sum_i e^{-p_i/W}\right).
 \tag{19}
$$
Thus $\exp(J_P(X)/W)$ is the harmonic mean of the positive numbers $\exp(p_i/W)$. This calculation subtracts two prices of actual tensors. No inverse object in the tensor semiring is assumed.

## 2 · Necessary condition and powers

Suppose there is a compatible $h$ at factor $s\ge1$. Pair $h_i=h(iX)$ with $f_i=f(iX)$, so $h_i\le s f_i$. Then
$$
 \frac1d\sum_i e^{-h_i/W}
 \ \ge\ \frac1d\sum_i (e^{-f_i/W})^s
 \ \ge\ \left(\frac1d\sum_i e^{-f_i/W}\right)^s
$$
by convexity on the nonnegative axis. Taking $-W\log$ gives (16). When $s=1$ the same conclusion follows from termwise comparison. At $s<1$ the convexity argument would fail, and the two normalized wires already exclude such a factor.

Conversely, let $m_P(X)=\min_i p_i$. By bounding the average using one maximal exponential and then by that maximum,
$$
 n\,m_P(X)\le J_P(X^n)\le n\,m_P(X)+W\log d . \tag{20}
$$
Apply (16) to $X^n$ and let $n$ increase. This proves condition 4, which gives condition 2 since $m_F(X)\le f(X)$. To conclude, [the compact choice lemma](fieldchoice.md) applies to the finite set of extensions of $H$ and budget $s f$. It yields a single extension, proving 1. This proof includes factors $s$ at the endpoint without an extra slack.

## 3 · How to combine failures explicitly

Suppose no one lower extension works. For each of the $d$ conjugates $h_j$ choose $X_j$ with $h_j(X_j)>s f(X_j)$. Use the union of their sites and one-letter padding. Choose $a_j$ strictly between $s f(X_j)$ and $h_j(X_j)$. For large $T$ take $n_j=\lceil T/a_j\rceil$. For the direct sum $X$ of $X_j^{n_j}$ across the union,
$$
 s f(X)\le \max_j n_j s f(X_j)+s W\log d<T,\qquad
 h_j(X)\ge n_j h_j(X_j)>T
$$
for every $j$ once $T$ is large. The first strict inequality follows since $\max_j s f(X_j)/a_j<1$ and the rounding and sum costs are bounded. The lower inequalities are projections. This proves $\min_j h_j(X)>s f(X)$. Finally any integer $n$ with
$$
 n\big(\min_j h_j(X)-s f(X)\big)>sW\log d
$$
gives a specific failure of (16) at $X^n$ by (20). This is an existence argument conditional on the separate violations and their values.

## 4 · Keeping one maximizing rule

On any input $Y$, (18) on powers and the ground inequality $H\le F$ give $\max_j h_j(Y)\le\max_i f_i(Y)$. If all the $f_i$ coincide we are done. Otherwise take $Z$ as in [the statement](fieldorder.md) §4. Write $a$ for the uniquely maximizing upper function and $b$ for a lower function with $b(Z)=a(Z)$. For any $X$,
$$
 n b(Z)+b(X)\le\max_i (n f_i(Z)+f_i(X)).
$$
The union of the supports may depend on $X$. The maximum on the right is eventually $n a(Z)+a(X)$ by finiteness of the orbit and strictness away from that function. Thus $b\le a$ everywhere. Conjugate the pair together to make the upper function the specified $f$. This is a sufficient condition. We do not assume there is always a separating $Z$ with equality of the maxima.

[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md

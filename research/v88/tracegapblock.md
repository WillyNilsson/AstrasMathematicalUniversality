# V88 · Why one matching governs all the scalar shifts

[Statement](tracegap.md) · [Coverage and conclusion](tracegapcover.md) · [Formal scope](tracegapchecks.md)

## 1 · Matching without assuming calibration of an optimizer

Use [the notation of the statement](tracegap.md). For any $P$ choose a finite-place extension $Q$ before imposing domination, at any fixed $w\mid v$. By [individual extension §§1–3](localorbit.md),
$$
              g=Q^\infty\text{ is ordinary homogeneous},\qquad g|_K\le H.
$$
This step uses the AAC extension and convexity arguments there. In particular we do **not** assume $g$ extends $H$. For ordinary prices the tag matrix $B=(\sigma e_j)_{j,\sigma}$ is free in both directions. Hence
$$
 g(E(C))=W\log\sum_\sigma e^{g(\sigma C)/W},
 \qquad H(E(C))=W\log\sum_\sigma e^{h(\sigma C)/W}.                         \tag{52}
$$

Consider a finite list $C_i$, with possibly different supports and widths $W_i>0$, such that $D_P(E(C_i))<\infty$ for all $i$. There is **one** $\rho\in\Gamma$ with
$$
                     g(\sigma C_i)=h(\rho\sigma C_i)\quad\text{for all }i,\sigma.       \tag{53}
$$
In fact let $u_{i\sigma}=g(\sigma C_i)$ and $v_{\rho,i\sigma}=h(\rho\sigma C_i)$. Finiteness of loss implies equality in the ground comparison on each $E(C_i)$ by dividing by the radius. Thus the exponential totals in (52) agree for each $i$, also after every permutation $\rho$ of the indicated form.

For any nonnegative integer multiplicities $m_{i\sigma}$ form $T=\bigotimes_{i,\sigma}(\sigma C_i)^{m_{i\sigma}}$. Compare $g$ and $H$ on $E(T^n)$, divide by $n$ and take $n\to\infty$. Use the actual union of the supports for each product. The log-sum correction is at most the fixed union width times $\log|\Gamma|$ before division. Bounding the lower maximum by its identity term from below gives
$$
              \sum m_{i\sigma}u_{i\sigma}
        \le \max_\rho\sum m_{i\sigma}v_{\rho,i\sigma}.
$$
Zero multiplicities cause no issue and the all-zero test is automatic. This extends to all nonnegative real weights by scaling and continuity. Use weights $e^{u_{i\sigma}/W_i}/W_i$ and take a maximizing $\rho$. The strict tangent inequality
$$
 e^{v/W}-e^{u/W}\ \ge\ e^{u/W}(v-u)/W
$$
is strict unless $v=u$. The left sides sum to zero and the right sides have nonnegative sum. This proves (53). Finiteness of $\Gamma$ also permits one matching on the entire collection of inputs with finite loss at this $P$ by the finite intersection property. It does not impose equality on other tensors.

## 2 · Integral projections onto place blocks

The entries of $E(C)$ over $L$ are obtained from the direct sum of the $\sigma C$ by $B$ at every site. For $t\in Z$ let
$$
       I_t=\{\sigma:\sigma^{-1}w=t\},\qquad \Pi_t=B\,\operatorname{diag}(1_{I_t})B^{-1}.
$$
The matrix $B^{-1}$ can cost something at $w$. Nevertheless **all $\Pi_t$ are integral at $w$**. For $u$ integral at every place over $v$, multiplication $u e_j=\sum_i(M_u)_{ji}e_i$ gives
$$
         M_u=B\,\operatorname{diag}(\sigma u)B^{-1}
$$
with entries integral at $v$ by the localized basis property. For each $n$ choose $u_n$ congruent to $1$ at $t$ and $0$ at the other places over $v$, to precision $n$ at each, by the Chinese remainder theorem. Then $M_{u_n}\to\Pi_t$ entrywise at $w$. The entries of $\Pi_t$ belong to $L$ and the integral ball is closed. No evaluation of $Q$ on a completed field is involved.

Write $A_t$ for the part of $E(C)$ coming from $I_t$. These parts are nonzero by invertibility. Splitting by the stacked projections at **every** site gives precisely the direct sum of the $A_t$, since distinct groups have disjoint column labels before applying $B$. Folding the separate copies recovers $E(C)$. Both maps are integral at $w$, so the local direct-sum identity at width $rW$ is exact:
$$
         P(E(C);ry)=rW\log\sum_t \exp(Q(A_t;ry)/(rW)).                         \tag{54}
$$
For each block (52) in its restricted form gives
$$
        \lim_{r\to\infty}\exp(Q(A_t;ry)/(rW))
                       =\sum_{\sigma\in I_t}e^{g(\sigma C)/W}.
$$
Here ordinary maps can use $B^{-1}$ without charge. The argument works in the presence of ramification.

## 3 · Exact change at first order

Let $b\in O_L\setminus\{0\}$ have $-\log|b|_t=\ell m_t$ with $m_t$ nonnegative integers. The corresponding block for $bC$ is obtained by $M_b$ on one site of $A_t$. On this block, after dividing by $\pi^{m_t}$ that action and its inverse are integral at $w$. Indeed on the tagged coordinates use the matrices
$$
       B\,\operatorname{diag}\big(1_{I_t}(\sigma)(\sigma b/\pi^{m_t})^{\pm 1}\big)B^{-1}.
$$
They are integral by the same approximation argument. Approximate $(b/\pi^{m_t})^{\pm1}$ at $t$ and zero at all other places over $v$. The targets are integral there and exact integral representatives modulo each required power exist. The two matrices compose to $\Pi_t$. Therefore the block price changes by exactly $-\ell m_t$ at every radius.

The difference in the two values in (54) is bounded by $\ell\max_t m_t$ in magnitude. The ordinary totals are equal. Finiteness of the two first-order losses is consequently equivalent. If finite, subtract the perturbed value from the original in (54) and let $r$ increase. With $x_t=Q(A_t;ry)/(rW)$ the two tangent bounds for $\log\sum e^{x_t}$ use probabilities proportional to $e^{x_t}$ and $e^{x_t-\ell m_t/(rW)}$. Both converge to the same proportions. By (53), putting $z=\rho w$ gives
$$
 \boxed{D_P(E(bC))-D_P(E(C))
      =\ell\sum_\sigma a_{\rho\sigma}(C)m_{\sigma^{-1}w}
      =\ell\sum_\tau a_\tau(C)m_{\tau^{-1}z}.}                                \tag{55}
$$
In particular the same $z$ works for every scalar pattern and for an entire list with finite baseline losses. We need no assertion that a matching or a place obtained this way is unique.

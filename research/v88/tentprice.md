# V88 · What can the polynomial measurements recover?

[Three constructions](calculus.md) · [The mixed-characteristic example](chargedgap.md) · [Checks](valuationchecks.md)

This is a deduction from [OpenAI SAC §§10–11][sac], especially Theorem 11.5 and Proposition 11.11. The inputs for the exact joint increment must be independent fresh residue variables with just their indicated taps. The upper bound for arbitrary inputs would not suffice.

## 1 · The list of orders

Let $A$ be an $m$ by $n$ matrix integral at $v$ over a number field, $m,n\ge1$. Write $\sigma_1\le\cdots\le\sigma_q$ for the $\alpha$-values of the nonzero Smith entries at $v$, where $q=\operatorname{rank}A$. Use the valuation ring **at this place**. Write $b_0=0$ and $b_k=\sum_{i\le k}\sigma_i$. By Smith reduction $b_k$ is the least $\alpha$ of a nonzero $k$-minor. The ideals of minors are unchanged by invertible integral point maps by Cauchy–Binet in both directions. Set
$$
 U_A(t)=\max_{0\le k\le q}(kt-b_k)=\sum_{i=1}^q(t-\sigma_i)_+ .
 \tag{1}
$$
In particular $b_k=\sup_{t\ge0}(kt-U_A(t))$ for $0\le k\le q$. These are [elementary prefix identities](lean/V88/HingePrefix.lean). The function also gives the price of $A$ at two points at distance $d>0$, since
$$
 \exp(P_d(A)/d)=\sum_i e^{-\sigma_i/d}
 =d^{-2}\int_0^\infty e^{-t/d}U_A(t)\,dt .
$$
Here the first equality follows from the actual direct sum rule and the second from integrating each hinge. Use zero for the exponential at a zero matrix.

## 2 · An exact window in the rescaled system

Fix a sector $I$ with $\omega(I)>0$ as in SAC, choose floor zero, and use the band $1\le r<2$ of the rescaled radius $r$. Use scale $\lambda_b=\lambda/b$ in SAC Definition 10.1 so $k(c)=\alpha(c)$ for constants, including determinants. One can start with the given individual price, extending along a nested exhaustion by finite Galois fields at a chosen place over $v$ via [local extension](localorbit.md). On the union the axioms hold since each instance uses finite data. Scale placements and values by $P_b(T;x)=P(T;bx)/b$ and use the Gauss extension of SAC Proposition 2.5. This uses the local construction of §7.4. No global expectation is taken.

Take every input $x_j$ fresh with just a zero tap in $I$, using the $p$ roots of $X^p-X$ in the algebraic closure, where $v\mid p$. They have distinct residues. The alphabet condition is $p\ge2$ for this band. Give each row of $Ax$ the same nonnegative bounded window $f(r)$ on the band and zero elsewhere. In SAC Definition 11.10 the stacked matrix has rows of $I_n$ and $A$. Choosing $k$ outputs gives a $k$-minor using the coordinates omitted from the identity. Conversely every such minor occurs. Thus at radius $r$ the maximum is
$$
 \max_k(kf(r)-b_k/r)=U_A(rf(r))/r .
$$
Proposition 11.11, with $d\mu_*=d\omega\,dr/r$, gives the joint increment
$$
 \omega(I)\int_1^2 U_A(rf(r))\,\frac{dr}{r^2}.
 \tag{2}
$$
For $f(r)=t/r$, $t\ge0$, this is exactly $\omega(I)U_A(t)/2$. An ideal window and an actual polynomial tensor are different objects. The next calculation supplies a physical family of polynomial contexts for recovery.

## 3 · One family of polynomial contexts

Use SAC Definitions 11.1–11.4 with prime set $\{p\}$, temperature $T>0$, scores $T,2T$ and constant $c=1$. At each $b$ and for each row $y$ of $Ax$ use a separate seed $w$ in the SAC alphabet $\Lambda_b$. This is the list of $(m_p-1)$st roots of unity and a separately labelled extra copy of $1$, with $m_p$ a power of $p$ in $[b^2,pb^2]$, at least two. Tap the whole label at $-T$. At $T$ add the leg
$$
 (u(y+dw))^i,\qquad 0\le i<b^2,
$$
using distinct formal variables per row, with Gauss weights $T/b,2T/b$. Include each $d$ in the inner scalar generators. Subtract the cone value of the context with $y=0$ in every such leg and everything else retained. These are differences **before taking limits**. All $y$ are supplied at zero from the original taps and locally integral.

By SAC Theorem 11.5 and the joint use in §11.3 the seed baselines cancel, and the zero contexts have zero window increment. The surviving joint reading has $rf(r)=T\min(r-1,2-r)$ in (2). Therefore the difference in the rescaled limit, divided by $\omega(I)$, is
$$
 \sum_i K(T,\sigma_i),\qquad
 K(T,s)=
 \begin{cases}
 T\log\!\dfrac{9T^2}{4(T+s)(2T-s)}, & 2s<T,\\
 0, & 2s\ge T .
 \end{cases}
 \tag{3}
$$
For $2s<T$ integrate $(T(r-1)-s)/r^2$ from $1+s/T$ to $3/2$, and $(T(2-r)-s)/r^2$ from $3/2$ to $2-s/T$. The nonlogarithmic terms cancel. The difference $9T^2-4(T+s)(2T-s)=(T-2s)^2$ gives strict positivity. This calculation is in the local cone formalism and uses its limit theorem. It does not assert equality with the cost of a single finite polynomial at one finite $b$.

Choose units with $\alpha(\varpi)=1$ or equivalently divide every $T,s$ and the output by $\alpha(\varpi)$ for a uniformizer $\varpi$. Evaluating at $T=2j+1$ now only sees orders $0,\ldots,j$ and has positive coefficient at $j$. Subtract the previously recovered multiplicities and divide by this coefficient. This determines all orders and stops when the known rank is reached. See [V88.Valued.read_injective](lean/V88/TentRows.lean). There is no uniform numerical conditioning claim.

**Normalization matters.** For a fixed algebraic-integer $A$ in the geometric limit of SAC Corollary 11.13 one uses $b\lambda_b\to0$, so every nonzero fixed minor has zero limiting penalty. With our common temperatures and scores the formula there gives $q K(T,0)$ in the same angular units. It is an intentionally different measurement.

## 4 · Returning to an arbitrary valuated list

At a fixed $z$ choose any basis $B$. Write every other vector as a row $(c_{ji})$ in that basis. Let $w_i=C_i(z)$ on $B$ and $a_j=C_j(z)$ on the other elements. Choose $t\ge0$ so large that every $\alpha(c_{ji})+t+w_i-a_j$ is nonnegative. Scale the columns and rows of $(c_{ji})$ by factors of costs $w_i$ and $t-a_j$ respectively. Denote the resulting integral matrix by $A$. If necessary first work with rational multiples of the uniformizer cost and pass to a finite extension. Then
$$
 f(z)=f_B(z)+U_A(t).
 \tag{4}
$$
Indeed, a replacement of $k$ basis elements has determinant ratio up to sign the corresponding minor of $(c_{ji})$. Its score change including the ratio is precisely $kt$ minus the cost of that scaled minor. If there are no other vectors the excess is zero. Arbitrary real weights follow by approximation, with a uniform strict choice of $t$ and a maximum over a finite set. This passage uses a family of matrices and possibly a limit, with no assertion that one fixed integral matrix encodes a continuum of arbitrary scores. Thus (1)–(3) recover exactly the local data appearing in the [two pressures](calculus.md).

## 5 · A distinction the total misses

In the [six-bit calculation](chargedgap.md) the two order lists agree except for $5,7$ versus $6,6$. Compare the actual integer matrix to the **integer diagonal control** with the orders from the characteristic-two calculation, in units $\alpha(2)=1$. This keeps both sensor inputs in characteristic zero. The ideal window difference in $U$ is $(1-|t-6|)_+$, invisible at every $t\le5$ and $t\ge7$. Its integral in (3) is zero through $T=10$ and positive for every larger $T$, since then the varying height samples an open interval in $(5,7)$. Both total orders are 374 and both ranks are 64. The geometric specialization gives the same answer for these controls. The local measurement tells them apart with **every** price at the chosen calibration. This is a distinction between inputs, with no evidence of incompatible witnesses.

[sac]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=96

# V88 · From the finite-place supremum to simultaneous residuals

**Status.** Hand proof for review. In [Eto v2, p. 25][eto] the author leaves open in the discussion whether the formally weaker Theorem 5.12 implies Rodgers's (2.3). The following argument uses only the upper bounds, the sum inequality and the supremum comparison on a prescribed global geometry. It gives the implication on each number field directly. It also works with an entrywise $\ell_1$ archimedean norm throughout. For a different argument from stronger local laws see [Rodgers §3.2][r].

## 1 · What is assumed

Work over one number field $K$. Write $n_v$ for the standard relative local degrees with $\sum_{v\mid p}n_v=1$ also at infinity. Use $|\cdot|_v$ extending the ordinary absolute values of $\mathbb Q$. Let $N_v$ be maximum entry norm at finite places and Frobenius norm at infinite places. Write $H$ for one geometric log value, $-\infty$ at zero, invariant under nonzero field scaling and additive on products. Use on each finite site set of width $w$ the bound
$$
 H(\textstyle\sum_{j=1}^r U_j)\le\max_j H(U_j)+w\log r .
\tag{1}
$$
This includes $w=0$. At each finite place suppose there are local log values $P$ additive on powers, satisfying (1) and
$$
 P(U)\le H(U)+\lambda\log N_v(U).
\tag{2}
$$
Require the following for the pointwise suprema $B_{v,\lambda}$ over the respective nonempty families, at arbitrarily small common $\lambda>0$, for all nonzero $K$-arrays $U$:
$$
0\le \sum_{v\text{ finite}}n_v\big(B_{v,\lambda}(U)-H(U)\big)
      +\lambda\sum_{w'\mid\infty} n_{w'}\log N_{w'}(U).
\tag{3}
$$
[OpenAI, ERH (4.2)–(4.4)][erh] supplies the cited interface. Its geometric $H$ is chosen before $\lambda$, field and array. With homogeneity of $H$, one $\lambda_0>0$ for all placements suffices in this hypothesis. Use $tP(U;y/t)$ at $t\lambda_0$, and multiply (3) at $y/t$ by $t$. Individual $P$ need no homogeneity. If the conventions for integral $U$ alone are used, scaling extends (3) by the scalar rule for $P$ and the product formula.

For a nonzero $K$-array $T$, $h=H(T)$, set
$$
 c_v(T)=\inf_{\eta>0}\ \liminf_{m\to\infty}
 \ \inf_{H(Z)\le m(h-\eta)} \frac{\log N_v(T^{\otimes m}-Z)}m .
\tag{4}
$$
Approximants are over $K$ with no requirement of integrality or uniform height. $Z=0$ is allowed. This is [Rodgers (2.2)][res] on $\mathbb Q$. We claim
$$
\boxed{\quad \sum_v n_v c_v(T)\ge0. \quad}
\tag{5}
$$
Take the infimum of finite sums including all infinite places and all denominator places of $T$, since outside these $c_v(T)\le\log N_v(T)\le0$.

## 2 · An immediate consequence on rational tensors

Over $\mathbb Q$, let $T$ be integral. Suppose at some length $m$ and prime $p$ there is $T^{\otimes m}\equiv Y\bmod p^b$ with $Y$ integral, $H(Y)\le m(h-\eta)$ for $\eta>0$. Apply (1) to $Y$ and the difference, using (2). For **each** admissible $P$,
$$
 mP(T)\le mh-\min(m\eta,\lambda b\log p)+2w\log2 .
$$
The bound is uniform in $P$. It therefore applies to $mB_{p,\lambda}(T)$ without interchanging a supremum and a sum. For a finite prime set of such approximations at the same $m$, (3) implies
$$
 \sum_{p\in P_0} \min\!\left(\frac{\eta}{\lambda},\frac{b_p\log p}{m}\right)
 \le \log\|T\|_2+\frac{2|P_0|w\log 2}{m\lambda}.
\tag{6}
$$
The omitted terms are nonpositive in (3). Choose $\lambda$ once so that $\eta/\lambda>\log\|T\|_2+1$. Then for all large $m$ no cap can be reached. This proves the simultaneous Frobenius congruence estimate at the **original** $H$. For one prime [Rodgers Theorem 2.2][res] already gives (5) over $\mathbb Q$. The same calculation with $\|T\|_1$ on the right proves $L_1(P_0)$ from the [weaker AAC bound](arithmetic.md). For rational arrays tested over a larger field sum over all places above each $p$.

## 3 · Synchronizing the local approximations

Here is a direct proof of (5), also controlling the residual at each infinite place. Fix a finite allowed set $\Sigma$ and finite real $a_v>c_v(T)$ there, even when a residual might a priori be $-\infty$. At each place there are $Z_{v,m}$ for **all sufficiently large** $m$, with
$$
 H(Z_{v,m})\le m(h-\eta),\qquad
 N_v(T^{\otimes m}-Z_{v,m})\le e^{ma_v}.
\tag{7}
$$
The positive $\eta$ can be common. These approximants have denominators supported on one fixed finite set of primes, and log norms bounded above by $O(m)$ everywhere, uniformly in the chosen places.

For completeness this is the block argument of [Rodgers Lemma 2.1][res]. At one place choose $c_v(T)<a'<a_v$ and arbitrarily large block lengths $k$ with a fixed gap $\eta_0>0$ and $T^{\otimes k}=E+Z$, $N_v(E)\le e^{ka'}$, $H(Z)\le k(h-\eta_0)$. Thus $H(E)\le kh+w\log2$ and $N_v(Z)\le2e^{kA}$ for $A=\max(a',\log N_v(T))$. In $r$ blocks keep words with at least $\rho r$ letters $Z$ as the new subtraction. Their sum has value at most $kr(h-\rho\eta_0)+2rw\log2$. The remaining norm is at most $\exp(kr(a'+\rho(A-a'))+2r\log2)$. First choose $0<\rho<1$ small, then **fix** $k$ large enough for both strict margins. Append fewer than $k$ copies of $T$ for arbitrary lengths, shrinking the margins if needed. All letters are now fixed, which proves the denominator and growth assertions. This selection is per place, with finitely many places.

## 4 · One subtraction for all infinite places

The approximations at different archimedean places in (7) need not be the same. In the real vector space $K\otimes_\mathbb Q\mathbb R=\prod_{w'\mid\infty} K_{w'}$ choose the idempotent equal to one at $w'$ and zero elsewhere. Approximate its coordinates in an integral basis by multiples of $2^{-Lm}$ using nearest integers. This gives $d_{w',m}\in K$ approximating it to $O_K(2^{-Lm})$ at **every** infinite place. This uses one coordinate per conjugate pair. The denominators introduce only primes over 2. Take $L$ fixed large compared with the norm growth rates in §3 and the finitely many $|a_{w'}|$.

Put $Z_m=\sum_{w'\mid\infty}d_{w',m} Z_{w',m}$ and $U_m=T^{\otimes m}-Z_m$. By (1), (7) and the archimedean approximation,
$$
 H(Z_m)\le m(h-\eta)+O(1),\qquad
 \log N_{w'}(U_m)\le ma_{w'}+O(1).
$$
Moreover $U_m\ne0$ and $H(U_m)=mh+O(1)$ for large $m$, by applying (1) both to the difference and to $T^{\otimes m}=U_m+Z_m$. The finite support and exponential growth assertions still hold, enlarging the support to include primes over 2. No extension of $H$ to completed coefficient fields was used.

## 5 · Uniform upper bounds at finite places

Let $\Sigma'$ add all denominator places from §§3–4 to $\Sigma$. At a new finite place put $a_v=0$, $Z_{v,m}=0$. This gives (7) there since $T$ is integral there. At each finite place in $\Sigma'$ write
$$
 U_m=(T^{\otimes m}-Z_{v,m})+(Z_{v,m}-Z_m).
$$
The first summand has $H$ at most $mh+O(1)$ and log norm at most $ma_v$. The second has $H$ at most $m(h-\eta)+O(1)$ and log norm at most $Cm$ for some common $C$. Choose an available $\lambda>0$ so small that $\lambda(C-a_v)\le\eta$ at every such place. By (1) and (2) we get
$$
 B_{v,\lambda}(U_m)-H(U_m)\le \lambda m a_v+O(1).
$$
No local maximizer is selected. Outside $\Sigma'$ the left side is nonpositive by integrality. Apply (3) to **one** $U_m$, divide by $\lambda m$ and let $m$ increase. This proves $0\le\sum_{v\in\Sigma}n_v a_v$. Decrease the finitely many exponents to the residuals, excluding $-\infty$ as well, and then take the infimum over $\Sigma$.

The proof works verbatim with the same replacement of all infinite norms by the entrywise $\ell_1$ norm. For any one application (3) and (4) must use the same archimedean norm. Replacing $\ell_1$ by Frobenius requires a further argument such as [signed extraction](extraction.md) on rational inputs.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=25
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29
[r]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[res]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md

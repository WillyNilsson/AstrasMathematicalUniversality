# V88 · An old expectation and a new code in one product

[Statement](codeagreement.md) · [Selection](codechoice.md) · [Proof status](capchecks.md)

## 1 · Local question with a global input

Use a complete comparison on $K$, and fix **one** infinite place $z$. Set $m_u(A)=\int P_u(A)\,d\mu_u$ for the **old** laws. These expectations are translation invariant. Write $n_u=[K_u:\mathbb R]/[K:\mathbb Q]$ at infinity. Fix a nonzero arbitrary $K$-tensor $T$ and a code tensor $Y$ with root phases as in [codeagreement](codeagreement.md), both placed. They can overlap at any sites.

For $A\ne0$ on a finite set of sites $S$, write $p_z(A)$ for the [R2 §3.2][r3] envelope. Thus $p_z$ is the limit divided by $m$ of the least soft cost at width $G(S)+\lambda$ of ordinary finite decompositions of $A^m$ over $K$, with $G$ half perimeter. Each term $U$ is charged
$$
 d_z(U)=h(U)+\lambda\log\|U_z\|_2.
$$
This ordinary sum width differs from the direct sum width $G(S)+\lambda/2$. By R2 Lemma 3.4 the envelope is unchanged by extra trivial sites, and for all large $m$ there is a decomposition with $\exp(o(m))$ terms of cost at most $m p_z(A)+o(m)$ each. In brief, start with a fixed good power, take products grouping its terms by counts and append a bounded remainder. Each group costs at most the initial soft cost times the number of blocks since $h$ pays width $G(S)$ for adding words and the log norm pays $\lambda$. The number of groups is polynomial for a fixed choice. Let the initial approximation improve slowly. Also any original sample is bounded by the envelope on $K$ by product additivity and the ordinary sum estimate, as in [completion §2](completion.md).

**Claim.** With $w=w(C)$ and $\beta=\frac12\log|C|$,
$$
 \boxed{p_z(TY)\ \ge\ m_z(T)+w+\lambda\beta.}
\tag{1}
$$
This is a product bound against the **old mean** on $T$. We do not substitute the independent supremum $p_z(T)$ for it.

## 2 · Prepare the fixed grid

Split the alphabet into $r$ prime-power cyclic ports. Fix a single [box](dualgrid.md) of side $R$, with $N=R^r$ tiles, $M$ checks and check code $D=C^\perp$. Use $m$ independent layers of this **same box**, with the same positions. The index $m$ is the exponent in the short decomposition. Unlike [the direct two-error proof](tilebound.md), here we keep the whole box fixed while $m$ grows. Use translations at the centers of the tiles. The $T$ legs undergo exactly the same translations as the $Y$ legs in their tile. They are never contracted.

Apply the sign, digit-shift and check contractions to the code registers only. For any choice $\omega$ of these masks let $\mathcal N_\omega$ be the resulting linear operation on the entire input format. The exact output on $N$ translated copies of $(TY)^m$ is
$$
 X_\omega=\left(\bigotimes_o (\tau_o T)^m\right) B_\omega
$$
where $B_\omega$ is the exterior of the code network. Its nonzero coefficients are roots of unity by unique decoding, and [the flux argument](dualgrid.md#4--its-value) gives
$$
 h(B_\omega)\ge mNw,\qquad
 \log\|(B_\omega)_u\|_2=mN b_R,\qquad
 b_R=\frac{M-N}{2N}\log|D|=O(1/R)
\tag{2}
$$
at **every** infinite $u$. This uses the exact support size $|D|^{m(M-N)}$. For coincident ports use a fixed generic perturbation to establish the combinatorial routing. All chosen masks and the support are independent of positions. Take the flux inequality back to the original positions by continuity, or compute by splitting a projection tie in any order refining the tie. Scalar codes need no grid.

Integrality gives $m_v(B_\omega)-h(B_\omega)\le0$ at finite places. At infinity put
$$
 d_u=\frac{m_u(B_\omega)-h(B_\omega)}{mN}.
$$
The old global comparison, (2) and the upper bounds give
$$
 0\le \sum_{u\mid\infty} n_u d_u,\qquad
 d_u\le\lambda b_R,\qquad
 \lambda b_R-d_z\le\frac{\lambda b_R}{n_z}.
\tag{3}
$$
Indeed each slack is nonnegative, and their weighted sum is at most $\lambda b_R$. This is the only use of arithmetic in the proof of (1). In particular no $d_u$ in (3) is a pointwise lower bound on samples.

## 3 · One mask for every term, with spectators

The following identity holds for **any** input $U$ on the whole box, without independence between its code registers, other registers, layers or tiles,
$$
 \mathbb E_\omega\|\mathcal N_\omega(U)_z\|_2^2
  = e^{2mN(b_R-\beta)}\|U_z\|_2^2 .
\tag{4}
$$
For each fixed exterior word, including all spectator indices, expectation over the independent port signs kills the cross terms between distinct assignments. Any difference is seen on a connected symbol. Conditional on the assignments, the independent digit shifts make the coordinate tuple on all $mN$ code registers uniform over the product alphabet. The sum over all internal and exterior check assignments gives $|D|^{mM}$ possibilities. Dividing by $(\prod_j |A_j|)^{mN}=(|C||D|)^{mN}$ gives (4), after summing the spectator coordinates. The estimate uses the uniformity of a **single** remapped word, not independent random permutations of whole arrays.

Take the short decomposition of $(TY)^m$ at $z$ at each translated center. The costs are unchanged since the geometry and norm are translation invariant. Expanding their product gives $J=\exp(o_R(m))$ nonzero terms $U_i$, with
$$
 d_z(U_i)\le mN p_z(TY)+o_R(m).
$$
Sum the squared energies in (4) divided by the input squared norms for these $J$ terms. For some common $\omega$ the total is no larger than its average. Thus each nonzero output satisfies
$$
 \log\|\mathcal N_\omega(U_i)_z\|_2
 \le \log\|(U_i)_z\|_2+mN(b_R-\beta)+\tfrac12\log J .
\tag{5}
$$
Dependence between terms is harmless. There is no need to have this same mask work for a different $z$, since (3) holds for **every** mask.

## 4 · Comparing the same output in two ways

Geometrically the operation is made of point maps and auxiliary tensors supported at just one point each. Its $h$-increase is at most zero. Use (5), the individual bound by $d_z$ on each term, and the ordinary sum inequality at the output. The width is fixed for this $R$, independently of $m$, so the price of adding $J$ terms contributes $o_R(m)$. We obtain
$$
 m_z(X_\omega)\le mN\big(p_z(TY)+\lambda b_R-\lambda\beta\big)+o_R(m).
$$
On the exact output, product additivity of each sample and **stationarity of the law** give
$$
 m_z(X_\omega)=mN m_z(T)+m_z(B_\omega)
 \ge mN\big(m_z(T)+w+d_z\big).
$$
The mask may depend on $m$. Combining with (3), dividing through and first increasing $m$ gives
$$
 m_z(T)+w+\lambda\beta\le p_z(TY)+\frac{\lambda b_R}{n_z}.
$$
Now increase $R$, with $z$ fixed. This proves (1).

The small average norm in (4) is used on a list of input vectors. Applying the operator norm bound to the check contractions would generally lose an exponential factor. The [exact controls](capchecks.md) include this failure.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md

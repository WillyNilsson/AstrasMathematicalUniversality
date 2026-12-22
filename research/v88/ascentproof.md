# V88 · Sending a geometric failure back to the rationals

[Statement](ascent.md) · [Short integer readings](ascentrows.md) · [Checks](ascentchecks.md)

This proves $1\Rightarrow2$ of the statement directly, before any use of modularity or a Liouville inequality. It is important that the price of an arbitrary tensor in the square format is capped by the price of the demand. An arbitrary supply for a tensor of smaller price need not have this feature.

## 1 · Producing underpriced arrays with a prescribed test radius

Assume a failure of (10) at one fixed $q$ and one proper nonzero ideal $\mathfrak a$ over $K$. Write $P$ for a finite normal closure over $\mathbb Q$ and extend $F$ to an ordinary flat $f$ on $P$ by [rigidity §5](rigidity.md). Write $O_P$ for the integers of $P$. The ideal $\mathfrak a O_P$ is proper by lying over. Nothing requires $f$ to be invariant under automorphisms.

Put $D_n=D(2^n)$, with entry set $X_n$ of size $2^{4n}$. We claim that for some $\delta>0$ the following holds for **every** $S\ge1$. There is an $M\ge1$ such that for every sufficiently large $n$ there is $u\in O_P^{X_n}$ satisfying
$$
 \max_x |u_x|_{\rm house}\le M^n,\qquad
 f(u)\le 4n\log2-\delta n,\qquad
 \begin{aligned}
 & h\in O_P^{X_n},\quad\max_x|h_x|_{\rm house}\le S^n,\\
 & h\cdot u=0\quad\Longrightarrow\quad h\cdot D_n=0 .
 \end{aligned} \tag{11}
$$
Dots are bilinear with no conjugation. We only need $n$ large, so $u$ cannot be zero. The order $\delta,S,M,n,u$ is part of the assertion. There is no upper bound on the growth of $M$ with $S$.

Indeed, use the [grid proof §§1–4](toleranceproof.md) with $x_v$ separately at the infinite places. Choose the negative tilts, a common $b>0$ and a common $0<\rho<1$ by strictness, absorbing the polynomial loss as in that proof. A single realization works at all embeddings by summing the normalized squared norms as in [the code argument](tolerancecode.md). For $m$ fixed and $\ell$ large the resulting size $Q=q^{m\ell}$ has
$$
 D(Q)=A+G'+E,\quad
 G'\in(\mathfrak a O_P)^{\lceil bm^2\ell\rceil},\quad
 \max_x |E_x|_{\rm house}\le Q\rho^{m^2\ell}.
$$
The value estimate (8) uses the **same** $g,\rho$ at every $m$. In particular the linear saving divided by $\log Q$ is independent of $m$, since the bracket in (8) is independent of $m$. The last term divided by $\log Q$ tends to zero with $\ell$ for each fixed $m$.

For a prescribed $c>0$ take $m$ large enough and $\ell=\lceil n\log2/(m\log q)\rceil$. Retain $2^n$ letters by matching injections. Then the error entries have house at most $e^{-cn}$ and every nonzero element of the displayed ideal has house at least $e^{cn}$ for all sufficiently large $n$. Indeed the house of such an element is at least the ideal norm to the power $1/[P:\mathbb Q]$ by divisibility of norms. We can make both rates arbitrarily large since $m^2\ell/n$ grows at least linearly in $m$. The projected main term is nonzero. Its price is at most $4n\log2-\delta n$ for a fixed sufficiently small $\delta>0$, using $\log Q-n\log2=O_m(1)$.

Take $c>\log(16S)+1$. For any row in (11) killing the projected $A$, $h\cdot(D_n-G')=h\cdot E$ is integral with house below 1. Thus it vanishes. Now $h\cdot D_n$ belongs to the high ideal and has house at most $(16S)^n$. Thus it too vanishes. Finally clear a common denominator of $A$ without affecting its price or its annihilators. A fixed positive integer clearing the three input letters, raised to $m^2\ell$, suffices. The path bound of [toleranceproof §2](toleranceproof.md) applies at every embedding, proving the height bound for this $S$. This proves (11).

## 2 · Staging the choices

Let $\Gamma=\operatorname{Gal}(P/\mathbb Q)$, $d=|\Gamma|$. Fix an arbitrary $B\ge1$. We will obtain for all sufficiently large $n$ a product
$$
 U=\bigotimes_{\sigma\in\Gamma} u_\sigma
$$
with integral entries of house at most $e^{O(n)}$. Its target is $D_n^d=D_{dn}$. We require two simultaneous conclusions.
$$
 \begin{split}
 &\max_{\tau\in\Gamma} f(\tau U)\le4dn\log2-\delta n,\\
 &\max_x |h_x|_{\rm house}\le B^n,\quad h\in O_P^{X_n^d},\quad
     h\cdot U=0\quad\Longrightarrow\quad h\cdot D_{dn}=0 .
 \end{split} \tag{12}
$$

Start with $d$ copies of the target and replace them in any fixed order. At a new slot $\sigma$ use $\sigma u$ from (11), with the rate chosen below. It retains the implication in (11) by applying $\sigma^{-1}$ to the row. Its price after $\sigma^{-1}$ is discounted by at least $\delta n$. Under any automorphism it costs at most $4n\log2$ by the four-wire upper bound. Thus for any common $\tau$ the slot $\sigma=\tau^{-1}$ alone pays for the discount in (12).

For the second assertion, suppose the previously chosen factors, including remaining targets, have entries bounded by $M^n$ at every embedding. Contract a row of bound $B^n$ against **all the other slots**. The resulting row at the new slot has entry bound at most
$$
     (16^d B M^d)^n.
$$
Use this as the next requested rate in (11). Vanishing on the product with the new factor implies vanishing with the target restored there. Then the preceding implication applies. The next height bound is the larger of the old one and the one just obtained. Each step retains all sufficiently large lengths, and the number of steps is fixed. This proves (12), also [AscentStages](lean/V88/AscentStages.lean) and [AscentPrices](lean/V88/AscentPrices.lean). The inputs need not be the same vector at the different slots.

## 3 · One ground array

Put $Q=2^{dn}$, $R=Q^{19}$ and choose $B=2^{19d}$ in (12). Choose an integral basis $(a_j)_{0\le j<d}$ of $O_P$. For a positive integer $b$ consider
$$
 r_j=\operatorname{Tr}_{P/\mathbb Q}(a_jU),\qquad
 Z=\sum_{j=0}^{d-1}b^j r_j
   =\operatorname{Tr}_{P/\mathbb Q}\left(\left(\sum_j b^ja_j\right) U\right).
$$
Take $b>Q^4 R\max_{j,x}|(r_j)_x|$, with $b\ge2$ of size $e^{O(n)}$. All $r_j$ are integral of exponential size by §2. For every integer row $h$ of entry bound $R$, vanishing of $h\cdot Z$ forces $h\cdot r_j=0$ for every $j$ by reducing successively modulo $b$. Negative readings are allowed since every absolute reading is strictly less than $b$. The nondegeneracy of trace then gives $h\cdot U=0$. Hence $h\cdot D_{dn}=0$ by (12). In particular $Z\ne0$, and its entries have magnitude at most $e^{O(n)}$.

Use the last trace formula for $Z$. It is a sum of $d$ scalar multiples of conjugates, over $P$. Since $Z$ is rational,
$$
 F_0(Z)=f(Z)\le4\log Q-\delta n+\Delta\log d . \tag{13}
$$
This uses only the ordinary sum inequality. A plain trace can lose the short-row implication. The scalar inside this trace is chosen for every short row at once.

## 4 · Applying (Err) and finishing the other implications

The [one-line alternative](ascentrows.md) with $Q^4$ entries has $(Q^4)^3/R=Q^{-7}<Q^{-6}$. The odd case is impossible by §3. Hence there are a rational $0\le c'\le1$ and an integral $V$ such that
$$
 \|D_{dn}/2-c'Z-V\|_\infty<Q^{-6}.
$$
The scalar cannot vanish, and $c'Z$ has polynomial real size in $Q$ with an exponent fixed before $n$ grows. Equation (13) contradicts (Err) for $\epsilon<\delta/(2d\log2)$. This proves $1\Rightarrow2$. If the starting assumption is instead the sparse odd-row test in [ascentrows](ascentrows.md), project the product in (12) to the desired binary size $2^k$ with $n=\lceil k/d\rceil$ before taking traces. A row on the smaller format extends by zero. The height bound and discount persist, with at most a bounded change of log size. Thus the same contradiction works.

The implication $2\Rightarrow3$ is the scalar calculation in [tolerance §3](tolerance.md). For $3\Rightarrow4$, repeat [the power padding argument](lowerproof.md) §1 over $K$, using houses. A cheaper supply produces a linear discount at **every** large binary length. Its high error lies in $2O$, normalized main size is at most $Q^{O(1)}$, and normalized real error at most $Q^{-5}$ at every embedding. This contradicts 3.

For $4\Rightarrow5$ apply [lowerproof §§2–4](lowerproof.md). The needed supply preorder and semiring compatibility over $K$, including grouping, dummy legs and independence of integral representatives, are given immediately after [OpenAI, Example 3.32, pp. 132–133][ell]. All other steps use ordinary linear maps, products, placements, convexity, wire rigidity and compactness as in that proof. For $5\Rightarrow6$ a rational modular comparison remains valid over $K$ by inclusion. The closing step is the cited rational square lemma and dominance.

[ell]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=132

# V88 · Changing the norm while keeping the flat

**Status.** Hand deduction with a named external geometric input. It applies [Rodgers's signed amplification][signed] to an arbitrary **specified** homogeneous flat satisfying a congruence inequality. We give both the short consequence of his lemmas and a derivation specialized to this case, retaining a quantitative bound for each prime. The geometric extraction theorem below is a dependency, and has not been replayed for these hypotheses in the V88 audit.

## 1 · The statement and the short deduction

Fix a homogeneous rational flat $F$ in [Eto v2][eto], with the zero convention of [retention](retention.md). For brevity write $L_1(P)$ and $L_2(P)$ for (1) of retention on **all placements and all alphabets**, at a fixed finite set $P$ of primes, with the entrywise $\ell_1$ and Frobenius norms respectively. One can identify a scalar or a one-point tensor by itself. At width zero use $s<F(X)=0$, which forces zero approximants and gives ordinary divisibility.

**Claim.** $L_1(P)$ implies $L_2(P)$, retaining the very same $F$ and $P$. The converse is immediate. Moreover we have [retention (3)](retention.md) with $N=\|\cdot\|_2$ for the original one-shot input, including unequal prime-by-prime ratios.

First take all finite $P$. A direct reading of [Rodgers, Proposition 6.2][signed] suffices. Take $\mathcal K=\{F\}$. Every passing subfamily is the singleton, minimality is automatic and one can take $C=2$. Indeed for ambient log box size at most $N\ge1$ the modulus lower bound would give
$$
 \frac1k\sum_p e_p\log p\ \ge\ \log\|X\|_\infty+2N\
 \ge\ \log\|X\|_1+N .
$$
Thus $s<F(X)$ is impossible by $L_1(P)$, including when $s<0$. There is no need to use the height allowance. This verifies the actual hypotheses used in **branch (a)** of Rodgers's Lemma 6.5. In his Theorem 7.1 use all first letters, singleton second letters, zero gain and dummy size one. This yields $L_2(P)$. His existence theorem selects a member. The proof of the estimate uses only the displayed properties, which here hold for the chosen singleton.

In particular $\mathcal A_1$ implies $\mathcal A_2$ in [Eto, Definition 5.2][eto]. For $N=\|\cdot\|_2$, the stronger $2^{\delta}\le 1+2u$ follows from retention. With the reverse implication of [Rodgers, Theorem 2.2][r] this answers the equality question posed immediately after Eto's Proposition 6.1 **subject to the cited inputs**. In the rest of this note we start directly at $L_1(P)$. This avoids any issue of whether one can replace the existential family in the statement of a cited theorem.

## 2 · The only extraction input needed for this derivation

Use [Rodgers, *An Arithmetic System of Measured Subspaces*, Lemma 5.26][binary], his reconstruction of binary extraction in the AAC development. In the case needed here an integral array has nonempty exterior legs at fixed positions and finitely many internal indices. Suppose that on repeating each internal index, with equality, at every position of an arbitrary nonempty finite list for that index the geometric value is at least $s$. Then, for any $\zeta>0$, some positive power admits a nonzero contraction to the exterior of value at least $\nu(s-\zeta)$ at power $\nu$. The contraction is by one zero-one row at each internal index, on its word of length $\nu$. The second alphabets $W$ of the cited lemma are singletons, so the extra lower bound there is zero. Padding different local alphabets by zeros is free. Repeating the successful rows on disjoint blocks gives arbitrarily large multiples $\nu$ with the same bound per copy.

Along with this input use joint convexity, translation invariance, the ordinary sum inequality at positive width, rational local restrictions, homogeneity and exact product values. See [Rodgers, Definition 3.1][g] and [Eto, §§3, 6][geo]. We take the binary extraction statement as a hypothesis if its reconstruction is in doubt. In particular we do not infer it from crossing rigidity alone.

## 3 · Boundary compression and integral signs

Let $X\ne0$ have $q\ge1$ legs with positions $y_i$, positive width $w$, $d$ entries and $f=F(X)$. Take a side parameter $l\ge1$, $M=(l+1)^q$ copies indexed by $a\in\{0,\ldots,l\}^q$, translated by $p_a=\sum_i a_i y_i$. For every $b\in\{1,\ldots,l\}^q$ group the legs $i$ from copies $b-e_i$ into one internal index at $p_b$. The remaining $q(M-l^q)$ legs are exterior. They include an untranslated copy's legs when $q\ge2$. The exterior log box size is
$$
 D_\partial=(M-l^q)\log d .
$$

Check the hypothesis of §2 with $s=Mf$. Upon arbitrary repetitions keep one position $z_b$ for each internal index and sum over its other repetitions. This leaves an ordinary product after separating the grouped legs. Subtract $p_a$ on each factor. For each leg $i$ the average of its positions over all copies is exactly
$$
 y_i+M^{-1}\sum_b(z_b-p_b).
$$
Hence joint convexity and translation invariance give the bound. Coincident nodes cause no problem since contractions can act on separate factors at one site. We obtain a nonzero exterior contraction of value at least $\nu M(f-\xi)$ with $\xi>0$ arbitrarily small. For a fixed side $l$ all estimates below take $\nu$ unbounded through multiples.

Replace the rows by integral signed rows, without a large coefficient multiplying the tensor used for congruences. For clarity here is a proof of the signing step following [Rodgers, Lemma 6.4][signed]. At each of the $b_0=l^q$ nodes restrict to the retained input words. Their numbers are at most $2^h$ for $h=O_l(\nu+1)$, $h\ge1$. For each retained word independently use $h$ fair bits. Put $a_0=1$, $a_j$ the product of its first $j$ bits, $a_{h+1}=0$ and $e_j=a_{j-1}-2a_j$. The digits lie in $\{0,1,-1\}$ with exact recovery $\sum_{j=1}^{h+1}2^{j-1}e_j=1$. Outside the retained subset set them all to zero. On the retained words the matrix $\sum_j\mathbb E(e_je_j^t)$ has diagonal $2-2^{-h}$ and off-diagonal $4^{-h}$. Its norm is at most two by row sums. Taking products over nodes bounds the expected **sum** of squared Frobenius norms of all signed outputs by $2^{b_0}\|X\|_2^{2\nu M}$. Indeed the vector of all exterior entries with a fixed internal assignment is a disjoint slice of the input array. Use the tensor product of the preceding quadratic forms and sum over exterior entries. Choose a realization at most this expectation.

By recovery and the ordinary sum inequality, at least one signed output $U$ is nonzero with
$$
 F(U)\ge\nu M(f-\xi)-w_\partial b_0\log(h+1),\qquad
 \log\|U\|_1\le\nu M\log\|X\|_2+\tfrac12\nu D_\partial+\tfrac12 b_0\log 2 .
\tag{6}
$$
Here $w_\partial$ is the fixed exterior width and the last bound uses Cauchy–Schwarz. Recovery coefficients are used only for the lower bound. Unlike simultaneous extraction for a compact family, one block suffices when $F$ is fixed.

## 4 · Keeping the arithmetic drop

Fix one-shot $B_p\equiv X\bmod p^{b_p}$, let $u_p=R(B_p)/R(X)$ and ignore primes with $b_p\beta(u_p)=0$. An empty remaining set gives the result. For each remaining prime choose $z_p>1$ and $0<t_p<1$ with $1+z_pu_p<z_p^{t_p}$. Write
$$
\gamma_p=w\log\frac{z_p^{t_p}}{1+z_pu_p}>0,\qquad D=\nu M.
$$
For this prime use the retained expansion of [retention §2](retention.md) on the $D$ original copies with threshold $t_p D$, **before** the selected signed contraction. Then apply that same contraction, getting an integral $V_p$ with
$$
 V_p\equiv U\bmod p^{b_p\lceil(1-t_p)D\rceil}.
$$
Integrality is essential here. The cost of the retained sum must be estimated at the correct widths.

After regrouping, fix the counts $j_a$ of $B_p$ among the $\nu$ factors at each translate. All ordered subsets with these counts have the same scalar multiplier, depending only on the total. Before contraction this part factors into $M$ sums. At one translate the normalized cost $R$ of its sum is at most $\binom{\nu}{j_a}u_p^{j_a}R(X)^\nu$. Multiplying geometric values by adding their logarithmic costs and using
$\binom{\nu}{j_a}u_p^{j_a}\le(1+z_pu_p)^\nu z_p^{-j_a}$
bounds each nonzero count part by $D(f-\gamma_p)$ in $F$. For $u_p=0$ the retained sum is zero. Each contraction acts by local maps. Only **after** it do we combine the at most $(\nu+1)^M$ parts at the exterior width. Thus
$$
 F(V_p)\le D(f-\gamma_p)+w_\partial M\log(\nu+1)
\tag{7}
$$
whenever $V_p\ne0$. At fixed $l$ take $0<\xi<\min_p\gamma_p/2$. By (6) and (7) the exterior ratios $R_\partial(V_p)/R_\partial(U)$ tend to zero. The orders of the limits avoid any uniformity assumption on $w_\partial$.

Apply [retention (3)](retention.md) with the $\ell_1$ size to $U$ and the $V_p$ at the exterior placement. Include ignored primes with exponent zero. Divide by $D$, take $\nu$ to infinity and use (6). The result is
$$
 \sum_p(1-t_p)b_p\log p\le\log\|X\|_2+D_\partial/(2M).
$$
Send $l$ to infinity, then take the suprema. This proves (3) of retention for the Frobenius norm. The converse in retention now yields $L_2(P)$.

## 5 · What is independent here

The core geometry, binary extraction, translated cube and signed recovery have explicit sources. The single-block argument above applies them directly at a given flat and at the same finite list of primes. The count-by-translate calculation retains the better constant from collecting scalar multiples. No modular monotonicity of the flat and no pre-existing estimate at the infinite place are assumed. Without the extraction step the elementary inequality $\|X\|_1\le\|X\|_2^2$ for integral arrays would give only $z^{2\delta-1}\le1+zu$. This gives no positive retention for $0<\delta\le1/2$ and does **not** establish the requested implication.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=20
[geo]: https://hexagonmath.org/pdf/2612.04265v2#page=27
[r]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
[signed]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-6.md
[binary]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-8.md
[g]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md

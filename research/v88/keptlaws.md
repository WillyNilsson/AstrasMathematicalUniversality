# V88 · From the AAC absolute-sum estimate to an adelic law with the same finite marginals

**Status.** Hand theorem for review conditional on [Rodgers R1 Lemma 5.26][r1] as used in [R2 Lemma 6.3][r6], the signed amplification in [R2 §3.3][r3], and the selection argument of [completion](completion.md). The external geometric extraction is a real dependency. This is a fixed-law variant. R2 already keeps the global geometry. We seek to keep every given finite-place distribution as well.

## 1 · Statement

On $K=\mathbb Q$ fix a homogeneous geometric log functional $H$, a rate $\lambda>0$, and any family of Radon probabilities $\mu_p$ on whole-plane finite-place prices for $H$ such that
$$
 \sum_{p\in I}\int (H(T)-P(T))\,d\mu_p(P)\le\lambda\log\|T\|_1
\tag{1}
$$
for all finite $I$ and nonzero integral placed tensors. This is the expected version of [arithmetic (2)](arithmetic.md). No independence or common optimizer is assumed. By [field laws §1](fieldlaws.md) a family satisfying (1) can be selected from that supremum comparison. We now **fix** it.

**Claim.** These same laws satisfy [completion (2)](completion.md) with the Frobenius residual at infinity. Consequently one can add an archimedean law as in R2 Definition 3.2 and retain every given finite marginal. In particular (1) holds with $\|\cdot\|_2$ in place of $\|\cdot\|_1$ for these very laws. The converse follows by bounding the archimedean contribution by its Frobenius upper bound. [The field extension argument](lawtower.md) addresses simultaneous comparison.

For AAC probabilities on functionals over the auxiliary real-power ring, it is their pushforwards on actual field arrays that appear in this statement. The original AAC probabilities can be kept as lifts of those marginals. There is no assertion of a unique lift, and one arbitrary admissible price need not satisfy the average inequality on its own.

## 2 · Prepare the one archimedean subtraction

Fix $T=T_0\otimes\prod_j D_{S_j}(l_j)$ integral as in [completion](completion.md), write $h=H(T)$, $G$ for its width and $\beta=\tfrac12\sum_j\log l_j$. Use the definitions $d_{p,t},L_p$ there. We must prove
$$
 \sum_{p\in I} L_p(T)+\beta\le c_\infty(T).
\tag{2}
$$
At width zero all entries are at one site and a strictly cheaper subtraction must vanish. The finite loss equals $-\log N_p(T)$, unchanged upon removing the labels. The inequality follows from the product formula on a nonzero entry of $T_0$ and $\|T\|_2=e^\beta\|T_0\|_2$.

Let $G>0$. Fix any finite $a>c_\infty(T)$, allowing at first a residual of $-\infty$. By [common lengths](reverse.md#3--synchronizing-the-local-approximations), for all large $m$ choose
$$
 U=T^m=E+Z,\qquad H(Z)\le m(h-\eta),\qquad
 \|E\|_2\le e^{ma},\qquad \|Z\|_2\le 2e^{mA},
\tag{3}
$$
where $A=\max(a,\log\|T\|_2)$, $\eta>0$. A fixed positive integer $b$ with $b^m E,b^m Z$ integral works for the whole sequence. Enlarge $I$ to contain primes dividing $b$, which suffices by nonnegativity. Put $C_p=-\log|b|_p$.

Fix $0<\rho<1$. The argument below proves for **each fixed** $t>0$
$$
 \sum_{p\in I}\int\min\left(d_{p,t}(P,T),
             \frac{t\rho\eta}{2\lambda}-C_p\right)d\mu_p(P)
 \le a+\rho(A-a)-\beta .
\tag{4}
$$
The truncation is essential. Individual prices need not be uniformly close to $tH$ at large dilation. Once (4) holds, increase $t$ to infinity. Both entries of the minimum increase, the second is unbounded, and the integrands are bounded below by $-C_p$. Monotone convergence yields the left side of (2) without $\beta$. Decrease $\rho$ to zero and then $a$ to $c_\infty(T)$. This also excludes $-\infty$.

## 3 · The extraction used, with its costs

Order the $q$ legs of $T$. In each copy assign the first occurrence of each shared label to the second letter of its leg. Put every other component in the first letters. For $U$ in (3) the product of second alphabet sizes is $e^{2m\beta}$. Repeating every leg at a common list of offsets of width $W$ increases $H$ by at least $2m\beta W$. Indeed the first factor retains its value by keeping one common translate. Each label gains exactly $W$ times the log of its size by Minkowski additivity of mean width. Thus the singleton family $\{H\}$ meets [R2 Lemma 6.3][r6] with no dummy multiplicity.

Choose a cube side $l$ and write $M=(l+1)^q$, $B=l^q$. Use the translated copies and $B$ internal nodes in that lemma. The number of exterior alphabets contributed by each original leg is $M-B$. Take $\nu$ a sufficiently large multiple of the extraction power. Write $D=\nu M$ and $N=mD$. For any fixed $\epsilon>0$ the construction of [R2 §3.3, (3.7)–(3.8)][r3] supplies **one** contraction $C$ with
$$
 X=C(U^{[D]}),\qquad H(X)\ge N(h-\epsilon),
$$
where $[D]$ denotes the prescribed translates with $\nu$ repetitions. It is integral at every prime and uses label permutations, selectors and signed rows. For every pattern $\omega$ of $E,Z$ in those $D$ slots the same contraction satisfies
$$
 \|C(\omega)\|_2
 \le 2^{(B+D)/2} e^{-\beta m\nu B}\prod_{i=1}^{D}\|\omega_i\|_2.
\tag{5}
$$
To specify the use of the cited argument, shift each original label independently and identically across its occurrences in that copy. The true tensor is unchanged. For an arbitrary pattern the second letters use fresh shifts conditional on the first letters when nodes are processed in the order of §3.3 there. The expected retained squared mass is bounded by the unrestricted squared mass times $e^{-2\beta m\nu B}$. Stack the nonzero normalized patterns, of which there are at most $2^D$. The signed recovery of [R2 Lemma 6.4][r6] gives (5) for each signed row product on one good choice of shifts. The original unsigned contraction on the true tensor is a rational linear combination of polynomially many such outputs at fixed $m,l$ as $\nu$ varies. Its $H$ is within any prescribed loss per copy of $h$. The ordinary sum inequality at the fixed exterior width costs $O_{m,l}(\log(\nu+1))$, so **one** output attains the stated $H(X)$ after shrinking the initial tolerance. No recovery scalar enters the chosen contraction.

## 4 · Retain the true finite prices through the archimedean subtraction

Expand the chosen $X$ by (3). Write $X=W+V$, where $V$ is the sum with at least $\rho D$ letters $Z$ and $W$ has the remaining words. As in [R2 §3.3][r3],
$$
 H(V)\le N(h-\rho\eta)+2DG\log 2+O_l(\log(\nu+1)).
\tag{6}
$$
Indeed $H(E)\le mh+G\log2$. Group by the number of $Z$ at each translate **before** applying the fixed contraction. A group factors over the $M$ translates. At each translate, summing its words costs at most $\nu G\log2$. There are at most $(\nu+1)^M$ groups and the final additions use the fixed exterior width $G_\partial$. This proves (6). In particular $H(V)\le N(h-\rho\eta/2)$ for large $m$ then large $\nu$. For $\epsilon<\rho\eta/4$ this gives
$$
 W\ne0,\qquad H(W)\ge N(h-\epsilon)-G_\partial\log 2
$$
for large $\nu$, by applying the ordinary sum inequality to $X=W+V$.

The original finite-place law is used **after** this construction. At the dilated exterior placement every finite price satisfies
$$
 P(X;t y_\partial)\le N P(T;t y),\qquad
 P(V;t y_\partial)\le tN(h-\rho\eta/2)+\lambda NC_p.
$$
The first inequality uses the **true** product, translation invariance and integrality of the maps. For the second, $b^N V$ is integral and the global bound applies. Use $W=X-V$ and the ordinary sum bound at $tG_\partial$. We obtain
$$
 \frac{d_{p,t}(P,W)}{N}
 \ge \min\left(d_{p,t}(P,T),\frac{t\rho\eta}{2\lambda}-C_p\right)
       -\frac{t\epsilon}{\lambda}
       -\frac{2tG_\partial\log 2}{\lambda N}.
\tag{7}
$$
The formula for $d$ is used also on rational $W$. Apply (1) at dilation $t$ to $b^N W$ and cancel the scalar using all primes over $b$. It gives $\sum_{p\in I}\int d_{p,t}(P,W)\,d\mu_p\le\log\|W\|_1$. This step would not follow from a different optimizing family for each tensor.

## 5 · Pay for the exterior and take limits

Write $r$ for the entry count of $T$. The exterior has $r^{m\nu(M-B)}$ entries. From (5), the triangle inequality over at most $2^D$ patterns, (3), and Cauchy–Schwarz,
$$
 \frac{\log\|W\|_1}{N}
 \le a+\rho(A-a)-\beta\,\frac BM+
 \frac{3\log 2}{m}+\frac{M-B}{2M}\log r .
\tag{8}
$$
Combine (7) and (8) with the original laws. For fixed $t,\rho,\epsilon,l,m$ take $\nu$ arbitrarily large through the indicated multiples. The extraction power can depend on all fixed data. Take $m$ and $l$ arbitrarily large using the common denominator base of (3), and decrease $\epsilon$ to zero at **fixed $t$**. We obtain (4). This finishes (2) and the claim.

The proof is for the rational geometry and rational coefficient arrays. For extensions of the resulting laws use [lawtower](lawtower.md). We have not presumed an extraction statement over arbitrary number fields.

[r1]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-8.md
[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r6]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-6.md

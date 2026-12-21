# V88 · The accuracy that detects the arithmetic estimate

**Status.** Hand theorem for review. We use only the ordinary spectral laws at one fixed placement. There is a direct connection between the single-prime question of [Rodgers §14][r] and the modularity question of [Eto §8][eto]. The distinction is the precision quantifier. This note gives a reduction, without a universal answer to either question.

## 1 · One target, one supply, one rate

Fix a nonempty finite set of sites and an ordinary spectral point $R$ over $\mathbb Q$. In the application $R=\exp(H/w)$ at any one positive-width placement. Use zero at zero. We need scalar invariance, multiplicativity, direct-sum additivity and monotonicity under rational local matrices. Ordinary subadditivity follows by folding the direct sum. Let $N$ be the entrywise absolute sum or Frobenius norm. Write $\ell(X)=\log_2 N(X)$ for nonzero integral $X$ on these sites, and put
$$
 c(X)=\lfloor\ell(X)\rfloor+1.
$$
This integer is chosen **before** any powers or maps. Consider the following rule for all nonzero integral $S,T$ on the sites, allowing different alphabets.

> If at **every** $n\ge1$ a single local image of $T^n$ by matrices with entries in $\{0,1\}$ is congruent to $S^n$ modulo $2^{c(S)n}$, then $R(S)\le R(T)$.

One image means a single product of local matrices, with no external sum of copies.

**Theorem.** This rule is equivalent to the [power test (1) of retention](retention.md) with $N$ at the prime 2. It is also equivalent to that test at **every finite prime list** with the same $N$. With $N=\|\cdot\|_1$ this gives [Eto's $\mathcal A_1$][a1] at the placement. With $N=\|\cdot\|_2$ it is the corresponding Frobenius condition. There is no need to change the norm for this theorem. The equivalence holds without a homogeneity hypothesis.

The rule stays equivalent if the premise is weakened in all three of the following ways at once.

* It suffices to have the images along an unbounded sequence of powers.
* Allow $2^{o(n)}$ rational local images and sum them. Their total output must satisfy the exact integral congruence, with no real error. There is no height restriction on the individual maps.
* Allow any real rate $c>\ell(S)$ with modulus $2^{\lceil cn\rceil}$ instead of $c(S)$.

Indeed, if $R(S)>R(T)$, the sum of those images has value at most $2^{o(n)}R(T)^n$. Its output is integral and the exponential gap contradicts the prime-2 power test. This proves necessity even for the weakened premise.

## 2 · Packaging a failure as one fixed pair

Suppose the power test fails at 2. There are an integral nonzero $X$, numbers $\eta,\gamma>0$ and arbitrarily large $m$ with integral $B$ such that
$$
 A=X^m,\qquad A=B+C,\qquad C\in 2^b\mathbb Z\ \text{entrywise},
 \qquad b\ge m(\ell(X)+\eta),\qquad R(B)\le 2^{-\gamma m}R(A).
\tag{1}
$$
Neither $B$ nor $C$ vanishes for large $m$. In particular $B=0$ would force $N(A)\ge2^b$.

Choose $k\ge2$ with $(k-1)(\ell(X)+\eta)>k\ell(X)$, then fix one sufficiently large $m$ in (1). Let $\Delta_l$ be a shared $l$-letter label on all sites. Use
$$
 S=A^k,\qquad
 T=\Delta_{2^k}\otimes B\otimes(B\oplus C)^{k-1}.
\tag{2}
$$
This is a fixed integral pair. With $u=R(B)/R(A)$, subadditivity gives
$$
 \frac{R(T)}{R(S)}
 \le 2^k u(1+2u)^{k-1}<1 .
\tag{3}
$$
Also $b(k-1)>k\ell(A)=\ell(S)$, hence $b(k-1)\ge c(S)$.

For every $n\ge1$ expand $(B+C)^{kn}$ in **ordered words**. Retain the words having at least $n$ copies of $B$. Each discarded word contains at least $(k-1)n+1$ copies of $C$, so the retained sum is congruent to $S^n$ at the required precision.

Here is a single zero-one image supplying that sum. The label in $T^n$ has $2^{kn}$ choices. Assign one to each binary word of length $kn$. On a discarded choice set all local maps to zero. On a retained choice mark the first $n$ positions occupied by $B$. Put the $n$ mandatory factors $B$ there in order. At every remaining position project one $B\oplus C$ to the indicated summand. Permute the factors to the desired order. Every site uses the same labels and the same permutations of slots. These maps have disjoint input blocks and all their entries are zero or one. A matrix can have many ones in an output row. The common label means the product of the maps adds exactly the specified words, without cross terms. No signed or rational **map** was used, even though the input entries can have signs.

This violates the rule at **all** powers with the same supply and proves sufficiency. It also shows how much the rule may be restricted. It suffices to test (2) when $A=B+C$, $C$ entrywise divisible by $2^b$ and $b(k-1)>\ell(S)$. The number of sites is unchanged. The alphabets can increase substantially. The explicit multiplicity $\Delta_{2^k}$ is charged in full in (3).

## 3 · Why one prime suffices without changing the placement

The argument here is a variant of the fixed-block and real-error arguments of [Rodgers §§2.2–2.4][r2]. It uses a single integer quotient.

Assume the power test at 2. Then the following is impossible along any unbounded sequence of $n$, with $a,d>0$ and $L<\infty$ fixed:
$$
 Y_n\ne0\ \text{integral},\quad D_n\ \text{rational},\quad
 N(Y_n-D_n)\le 2^{-an},\quad N(D_n)\le2^{Ln},\quad
 R(D_n)\le2^{-dn}R(Y_n).
\tag{4}
$$
This is [carries §2](carries.md) with $N$ throughout. To recall why denominator control is unnecessary, first handle the case $d_0^nD_n$ integral with fixed $d_0$. Round $2^{Jn}$ down to a multiple $M_n$ of $d_0^n$ with $J$ sufficiently large. The nonzero array $2^{Jn}Y_n-M_nD_n$ has size at most $2^{Jn+1-an}$, is congruent to $-M_nD_n$ modulo $2^{Jn}$, and the ratio of their values tends to zero. This contradicts [retention (4)](retention.md). For arbitrary denominators, **fix** one large $n$ in (4), then take powers in a new variable. Keep words with more than a fraction $t$ of $D_n$ in $(D_n+(Y_n-D_n))^r$, where $tL<(1-t)a$. The error is exponentially small. Regroup as in retention with $z=2$ to get an exponentially small ratio since $1+2^{1-dn}<2^t$. One denominator raised to the $r$th power now suffices. Both norms used here are multiplicative and satisfy the triangle inequality.

If the simultaneous power test failed, take the bad powers at a finite list of primes. Combine their integral approximants by the Chinese remainder theorem. The result $B$ satisfies (1) with $2^b$ replaced by one integer $Q$ and $b=\log_2 Q$. Its $R$-ratio is at most the sum of the individual ratios by scalar invariance and subadditivity, so the gap remains exponential. The height of $B$ is unrestricted.

Choose $k$ as above and fix a single such block with $u$ small enough for (3). The retained sum $W_n$ of §2 now satisfies
$$
 S^n=W_n+Q^{(k-1)n} Z_n,\qquad R(W_n)\le R(T)^n,\qquad N(W_n)\le(N(B)+N(C))^{kn}
$$
with integral $Z_n$. Thus $Y_n=Z_n$ and $D_n=-W_n/Q^{(k-1)n}$ violate (4). The real error is bounded by $(N(S)/Q^{k-1})^n$, strictly exponentially small. The value of $Z_n$ is at least $R(S)^n-R(T)^n$ by scalar invariance, and the ordinary sizes have fixed exponential growth after the block is fixed. This proves the equivalence for all finite lists.

## 4 · The remaining precision issue

The [height-free implication](free.md) converts an unbounded precision rate to modular comparison. Here even one rate just above $\ell(S)$ is enough to test the full congruence estimate for a **given** spectral point. These quantifiers can be compared without identifying two global choices.

* If a modular flat failed the absolute-sum estimate, there would be a fixed pair (2) with the explicit zero-one maps at every power. That pair cannot have the all-rate modular comparison, by the strict price gap. Nor can it have the height-free all-rate comparison.
* To deduce the absolute-sum estimate from modularity it would suffice to raise precision to arbitrary rates on just the pairs of §2, allowing the two errors and bounded dyadic maps of [Eto Definition 4.1][m]. For **all** modular spectral points on the fixed sites this sufficient condition is also necessary by [OpenAI ATG Lemma 5.3][spectrum], at two or more sites. For just the points that extend to plane geometries such necessity would require a further argument.
* This does not establish that upgrade. The proof of [free §2](free.md) discards products with more than $\delta k$ exceptional blocks. Its output divisibility rate is at most what a fraction $\delta$ of the input rate can guarantee. Sending the copy slack to zero can force $\delta$ to zero.

With the [two-error argument](carries.md), the implications for flats are $\mathcal A_1\Rightarrow(\mathrm{Mod})\Rightarrow(\mathrm{Mod}^{\rm free}_2)$. The first also follows by the absolute-sum version of §3 applied to the two integral rows of that argument. The one-rate rule gives an equivalent reformulation of the leftmost assumption with zero-one maps. See [sharpness](precisionlimit.md) for what breaks below this rate.

[r]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-14.md
[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=37
[a1]: https://hexagonmath.org/pdf/2612.04265v2#page=20
[m]: https://hexagonmath.org/pdf/2612.04265v2#page=16
[spectrum]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=13

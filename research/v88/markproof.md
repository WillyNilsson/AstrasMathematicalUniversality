# V88 · The three prices at a fixed prime

[Objects and statement](marks.md) · [Integral structure](markrank.md) · [Sum over the other primes](marktail.md)

## 1 · Why the two definitions agree already before regularization

Let $X$ be an integral matrix of rational rank $R$ at two points at distance $d>0$, with nonzero Smith entries $s_i$ at $p$ in order of increasing $\operatorname{ord}_p$. With scalar rate $1/\log p$ the price has to be
$$
 P_{p,d}(X)=d\log\sum_{i=1}^R \exp(-\operatorname{ord}_p(s_i)/d).
 \tag{1}
$$
This follows at once from integral equivalences and the two-site direct sum. In particular any law on such prices gives the same answer. A pointwise supremum over any **nonempty** class of them has this value, without any conclusion that it is itself a price on larger formats.

The [unlabelled envelope](minorants.md) with $H_d=d\log\operatorname{rank}$ gives (1) already on the **first** decomposition infimum. Indeed for any decomposition $X=\sum X_j$ list $N_p(X_j)$ with repetition $\operatorname{rank}X_j$, in decreasing order. Its $i$-th number is at least $|s_i|_p$. Otherwise the sum of terms with norm at least $|s_i|_p$ would approximate $X$ with strictly smaller error using rank less than $i$. In Smith coordinates the upper $i$ by $i$ block of that sum is invertible, since dividing each row by the corresponding diagonal element gives the identity plus entries of norm less than one. This is a contradiction. Raising the listed numbers to the power $1/(d\log p)$ and summing proves the lower bound. Decomposition in Smith coordinates proves equality. Products preserve it, so power regularization leaves the answer unchanged.

This is why here the [AAC ground condition](groundtests.md) with the calibrated ordinary geometry and the [whole-plane ERH reading](bidirectional.md) can be compared on the same matrix. For the unlabelled infimum the calculation itself assumes no extension theorem. A law constrained by a global majorant still needs to exist if one uses that law.

## 2 · A balanced four-input calculation at arbitrary positions

Put $\ell_{ij}=\alpha(d_{ij})$ for any fixed absolute-value cost, with zero cost in the ordinary case. For each $j=1,2,3$ let $k,l$ be the remaining two indices other than $0,j$, and set
$$
 y_j=\frac{x_0+x_j-x_k-x_l}{2},\qquad
 b_j=\frac{\ell_{0j}+\ell_{kl}}2 .
$$
For the prescribed half-degree vector the dual of [the exterior pressure](sector.md) has the exact value
$$
 L=\mathbb E\max_{j=1,2,3}\{|y_j\cdot Z|-b_j\},
 \tag{2}
$$
where $Z$ has isotropic logistic projections.

To verify this subtract the half sum of the four scores from each basis value. Also subtract the common centered random term $(\sum_i x_i)\cdot Z/2$, of mean zero. The two complementary choices for $j$ now give their maximum as
$$
 \left|y_j\cdot Z+\frac{t_0+t_j-t_k-t_l-\ell_{0j}+\ell_{kl}}{2}\right|-b_j .
$$
The three shifts can be made zero simultaneously. Put $s_j=(\ell_{0j}-\ell_{kl})/2$, $t_0=\sum_j s_j/2$ and $t_j=s_j-t_0$. These scores minimize the expectation since the maximum of the three shifted absolute values less their respective costs is convex in the shifts and the expectation is even under their simultaneous negation. This argument is also [a pointwise two-sample inequality in Lean](lean/V88/PairBalance.lean).

## 3 · The three cuts

For cut $J$, only $y_J$ is nonzero and it has length $d$. The other two costs are nonnegative, at least one zero, by pairwise coprimality. With $k_p=\operatorname{ord}_p M_J$ and $\lambda_p=1/\log p$, (2) becomes
$$
 L_p=\mathbb E(d|Z_1|-k_p/2)_+=2d\log(1+e^{-k_p/(2d)}).
$$
This follows by integrating the tail $2/(1+e^u)$ for $u\ge0$. The ordinary answer is $L_0=2d\log2$. Thus the fixed-prime limits give the summands in [the main formula](marks.md). The finite error for either value **before** division by $n$ is bounded by
$$
 4d\,[1+(1+5\lceil\log_2 n\rceil)\log(1+2n)]
$$
by the exterior part of the [sector theorem](sector.md). This works simultaneously for the cuts with arbitrary primitive $a,b,c$ and at arbitrary nontrivial primes. [The next bound](marktail.md) handles the possible appearance of new primes as $n$ grows.

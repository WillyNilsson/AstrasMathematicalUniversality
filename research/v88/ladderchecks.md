# V88 · Uniform constants, small entries and independent checks

[Statement of the comparison](factorial.md) · [Earlier formal test](fourchecks.md)

## 1 · A numerical constant that does not count the bad primes

At an unramified prime use the somewhat looser bound
$$
 E(p)=\frac{\log p}{p^2}+\frac1{p^2-1},\qquad
 G(x)=\frac{\log x+2}{x-1}.
$$
For real $x\ge2$,
$$
 G(x)-G(x+1)=\frac{\log x+2}{x(x-1)}-
    \frac{\log(1+1/x)}{x}\ge E(x).
$$
Indeed use $\log(1+1/x)\le1/x$ and $2/(x(x-1))-1/x^2\ge 1/(x^2-1)$. Thus $\sum_{p\ge2}E(p)\le\log 2+2$ even if composite integers are included.

For $K=\mathbb Q$ the error in (21) is bounded by $R(\log 2+2)/\log R$. In (23) one can use
$$
 12q\frac{\log 2+2}{\log4}+\frac{3\log4}{8\log2}.
$$
The second term allows for the three roundings, since $g/\lambda=1/2$. For general fixed $K$ add to the first bound, for each ramified rational prime $p$, at most $\log p$. To see this directly, separate out the tail as usual. The initial local log lies in $[0,\log R]$, and the target local log after converting weights is $\log(R/r_v)/e_v$ in the same interval. The error of their difference after division by $\log R$ is at most one times $\log p$. Sum with weights $e_v f_v/d$. This estimate avoids any uniform-in-field assertion.

## 2 · The large factorials can be replaced exactly

In each of the three primitive matrices choose one nonzero maximal minor. Let $H$ be the product of the absolute rational norms of these minors. Their norms are positive integers. One may also take their least common multiple. For each matrix and every finite place $v$, the order of $H$ is at least the largest Smith order. Indeed a minor divides its field norm in the ring of integers, and its order is at least the sum of the Smith orders. We may take $B=\max(2,H)$.

Replace $n!$ in the lower block by the ordinary remainder $u_n=n!\bmod H$, **including** zero if it occurs. Congruence modulo $H$ gives
$$
 \min\{k_i,\operatorname{ord}_v(u_n)\}
 =\min\{k_i,\operatorname{ord}_v(n!)\}
$$
for every Smith order $k_i$ with the convention $\operatorname{ord}_v(0)=+\infty$. Hence all finite readings and the rank in characteristic zero survive. This applies to every positive rate and distance. It can change the archimedean values. The lower entries now need only $O(\log B)$ bits, with no factorization of $H$ needed. This says nothing about the time to compute a factorial remainder, nor the size of the expanded tensor product.

**Negative control.** Take $X=\operatorname{diag}(1,8)$, $n=2$. Modulus 2 has all the relevant primes but loses multiplicity. The second order is 1 before replacement and 3 afterwards.

## 3 · Formal scope

The separate [joint-source build](lean/replay.py) includes the following components.

| File | Checked statement |
|---|---|
| [LadderPrime](lean/V88/LadderPrime.lean) | The actual factorial has zero order before $p$, order at least $h$ after $hp$, and order at least $k$ at an endpoint $B\ge p^k$. Its order is nondecreasing. |
| [LadderTel](lean/V88/LadderTel.lean) | Logarithmic increments, the inequality for $G$ and the finite telescoping bound. |
| [LadderTail](lean/V88/LadderTail.lean) | Factorial blocks and the geometric tail through any cutoff, including a partial final block. |
| [LadderLocal](lean/V88/LadderLocal.lean) | The local error is at most $RE(p)$ for any vector of contributions in $[0,1]$ whose sum lies in $[r,r+R/p^2]$, with $r\ge1$. |
| [LadderRound](lean/V88/LadderRound.lean) | Summation by parts and the one-sided error for real weights rounded down, on every decreasing sequence ending at zero. |

The cited local theorem takes the unit and excess bounds as hypotheses. Applying it to local Smith orders, the general number-field passage, the matrix construction, the modular replacement and the final implication in (23) remain hand arguments at this checkpoint. The separate [rank criterion](fourtest.md) has a different formal status.

## 4 · Reproduction and handoff

Run `python3 -B diagnostics/ladder88.py` (5,639 controls) or append `--all-pairs` (71,101). The [diagnostic](../../diagnostics/ladder88.py) covers every coprime $0<a<b$ with $a+b\le22$ or 72 respectively. It forms the three signed cuts, obtains orders by local elimination, and compares the stacked matrix directly with the prediction from those orders. The extended run includes 52,996 stack checks, 6,198 local error tests, 2,379 checks of summation by parts and total error, 7,137 cumulative floor checks and 2,379 comparisons evaluated via tensor additivity. The coefficients are $3/5,2/3,1$ and the test constant is 7. These finite controls test the identity with error, not the truth of an asymptotic inequality for a particular constant.

The last twelve controls address the small-modulus example and [the quartic table](paddingfield.md) for $1\le n\le11$. In this table orders are multiples of the ramification index. The two conjugate inputs have equal aggregate differences and different weighted rank sums. This is compatible with **bounded error** for a fixed field. Prime orders, ranks, local power sums and floors use integer or rational arithmetic. Logarithms and the accumulated error checks use absolute tolerance $10^{-10}$. No large tensor is expanded.

Review the hypotheses on primitivity and on the maximum order before moving between integral and normalized data. Next, test whether the same comparison can be expressed using the actual margins of the product inequalities, including the archimedean terms.

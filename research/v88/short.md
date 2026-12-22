# Can very large coefficients keep the number of relabelled terms fixed?

[Short sums](shortproof.md) · [Signs and cancellation](shortsigns.md) · [Checks](shortchecks.md) · [Signed upper bound](walsh.md)

**Answer for the sign tensor.** No, even in the presence of the two arithmetic errors, if the maps have the prescribed linear height bound. The lower bound here is polynomial. It still allows subexponential width.

## 1 · The comparison being tested

Read [Eto v2, Definition 4.1](https://hexagonmath.org/pdf/2612.04265v2#page=16) and the question in [Remark C.16](https://hexagonmath.org/pdf/2612.04265v2#page=62). Fix $n\ge1$ and let $N=2^n$. Use the sign input $T_{-1}^{\otimes n}$ from [the preceding section](walsh.md). Suppose the full crossing is written as

$$
 X_N=P+M Z+L,\qquad M\ge 2^n,\qquad Z\text{ integral},\qquad |L|_{\max}\le 2^{-n}.
$$

Here $P$ is a sum of $m\ge1$ local images, one per shared label. Each of the four leg maps for each label may permute the words differently and multiply them by arbitrary dyadic scalars of height at most $Kn$, where $K\ge1$ is an integer. Here the absolute value of the scalar and its reduced denominator are each at most $2^{Kn}$, as in [Eto v2, §4.2, p. 15](https://hexagonmath.org/pdf/2612.04265v2#page=15). The bound on a reduced numerator can be as large as $2^{2Kn}$. Zero scalings are allowed. The same assumptions on the **first two** maps suffice, with arbitrary real scalings allowed on the last two.

Put $s=m+1$. Then

$$
 \boxed{n\le128(K+1)s^3(1+\log_2 s).}
$$

For fixed $K$ this forces $m=\Omega_K((n/\log(n+1))^{1/3})$. The statement applies in particular to $M=2^{cn}$ and $|L|_{\max}\le2^{-cn}$ at every integer $c\ge1$. There is no requirement that $c$ exceed $K$. Their order in the definition matters.

## 2 · Meaning and limits

The [earlier coefficient bound](walshcost.md) forces exponentially many terms with subexponential local maxima. It permits a constant count as soon as the local coefficients are large enough. Here even very large cancellations cannot keep the count bounded at fixed linear bit height. The proof uses the bounded number of possible short integer sums of the row data. A number of common sign patterns in each column must satisfy exact linear equations after both errors have been eliminated. Orthogonality then forces the retained set of rows to be small.

For a fixed diagonal order with zero real error and precision $k>n$ the required number is exactly $2^n$. If arbitrary independent relabellings are allowed we have a signed construction of order $2^{n/2}$. The present result leaves a gap for large scalings. It does not settle whether a positive exponential rate is necessary, whether the unrestricted modular comparison holds, or whether the analogous geometric order holds. Dense maps and per-label mergers of input letters are outside the theorem.

**Status.** Hand theorem with [separate Lean components and negative controls](shortchecks.md). No priority claim.

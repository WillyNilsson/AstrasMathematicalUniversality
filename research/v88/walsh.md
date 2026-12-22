# Letting each label reorder one wire changes the exponent

[Proof](walshproof.md) · [Lower bound with both errors](walshcost.md) · [Lean and explicit maps](walshchecks.md)

**What changes.** In [Eto v2, Remark C.16, pp. 62–63](https://hexagonmath.org/pdf/2612.04265v2#page=62), the fixed diagonal count for $T_\kappa$ is followed by a question about allowing relabellings. The **same count** is false with independent relabellings across summands, already for $\kappa=-1$. Here is an exact restriction with signs and permutations. Only one wire needs a different permutation from label to label. Its cost has square-root order, and that order is sharp with bounded weights. We have no exponential count lower bound here for unrestricted dyadic weights.

Use the definitions of [Eto v2, §§7.1–7.2](https://hexagonmath.org/pdf/2612.04265v2#page=31). The input $T_{-1}$ has entries $\delta_{ij}\delta_{kl}$ except that the entry at $0000$ is $-1$ instead of $1$. Take $n$ tensor powers, grouping like sites. Exchanging 0 and 1 in every bit of every index makes the coefficient on the two equal pairs

$$
 H_n(x,y)=(-1)^{\langle x,y\rangle},\qquad x,y\in\{0,1\}^n.
$$

The target $X_{2^n}$ has all coefficients one there. A shared label of size $m$ allows the sum of $m$ independently transformed copies of the input power. Each leg map per label is a signed permutation in our even-power construction. Across labels, contributions **are added**. This is different from the single-copy no-merging condition in Proposition C.13.

## 1 · Exact restriction

Let $n=2r$, $r\ge1$, and $q=2^r$, so the alphabet has size $N=q^2$. There are $2q-1$ permutations $\pi_s$ of the alphabet, with repetitions allowed, and sign functions $\alpha_s,\beta_s$, satisfying

$$
 \boxed{1=\sum_{s=1}^{2q-1}\alpha_s(x)\,H_n(\pi_s(x),y)\,\beta_s(y)
          \quad\text{for all }x,y.}
$$

To implement a summand, both horizontal sites read input $\pi_s(x)$ at output $x$. Apply $\alpha_s$ at just one of them. Both vertical sites keep their labels, with $\beta_s$ at one of them. Unequal pairs still vanish. This proves an exact restriction over the integers, hence also with zero high and real errors and with dyadic entries of bounded height. For odd $n$ tensor with two single-bit terms, one for each surviving row with its two column signs corrected. This uses zero multipliers as well.

## 2 · Baseline and numerical sizes

For fixed diagonal maps, summing $m$ copies multiplies the coefficient matrix entrywise by a matrix of rank at most $m$. In characteristic zero exact recovery therefore requires $m\ge N$ since $H_n$ is its own **entrywise** inverse and has rank $N$. The same lower bound holds with an integral congruence error divisible by $2^k$, no real error and $k>n$. Indeed the multiplier $M$ is integral and $M=H_n+2^k Z$ for integral $Z$. Since $H_n^{-1}=H_n^{\mathsf T}/2^n$ as a matrix, $H_n^{-1}M$ reduces to the identity modulo two. Hence $M$ is nonsingular. Splitting into $N$ rows achieves equality. This is the high-precision case of Eto's formula with $v_2(-1-1)=1$.

| Bits $n$ | Fixed diagonal, exact or $k>n$ with zero real error | Signed construction, exact | Unit-budget lower bound, exact |
|---:|---:|---:|---:|
| 2 | 4 | 3 | 2 |
| 4 | 16 | 7 | 4 |
| 6 | 64 | 15 | 8 |
| 8 | 256 | 31 | 16 |
| 10 | 1,024 | 63 | 32 |
| 20 | 1,048,576 | 2,047 | 1,024 |

The last column uses [Cauchy–Schwarz](walshcost.md) even with four independent permutations and coefficients of size at most one. For signs with no zeros and matched permutations, exact recovery requires an odd number of terms, improving the even lower bound by one. Thus three terms are optimal in this signed matched class at $n=2$.

## 3 · Implication and boundary

Over the even powers the exact signed count has exponential rate $1/2$ in bits per input, compared with $1$ in the fixed diagonal class. The same rate holds for the corresponding class with zeros on all powers, and with both prescribed errors at any integer precision $c\ge1$. The upper bound is exact recovery. The [cost theorem](walshcost.md) gives the lower rate and explains the odd-power case.

If the relabelling is **common across all summands**, the fixed-order rank argument still applies after undoing the common permutations that preserve the matched pairs. Our separation uses independent choices per summand. It disproves persistence of the numerical lower bound in that setting. If the intended question asks only for some positive exponential rate with arbitrary scalings, it remains open here.

No conclusion follows about $X_2\preceq_M T_{-1}$ with the full maps of [Definition 4.1](https://hexagonmath.org/pdf/2612.04265v2#page=16) or about the four-site extraction rate $r(-1)$. The known geometric value of $T_{-1}$ is already maximal by Eto's Theorem 7.8. The gain concerns the cost of arithmetic certificates under a change in the allowed operations. We make no priority claim.

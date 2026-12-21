# V88 · Sharpness of the uniform precision factor

**Status.** Hand proof. [The one-rate rule](precision.md) uses $c(S)>\log_2N(S)$. Neither a low real error nor large coefficients in the maps are needed to see the limitation.

Fix $0\le\alpha<1$. Replace $c(S)$ by
$$
 c_\alpha(S)=\lfloor\alpha\log_2 N(S)\rfloor+1.
$$
For either the entrywise absolute sum or Frobenius norm there are primitive integral diagonal matrices $S,T$ such that $\operatorname{rank} S>\operatorname{rank} T$, yet at **every** $n\ge1$ a single local image of $T^n$ by partial permutation matrices agrees with $S^n$ modulo $2^{n c_\alpha(S)}$. The same pair can be used for both norms. Partial permutations have at most one nonzero entry per row and per column.

## 1 · A small instance of the construction

Use
$$
 X=\operatorname{diag}(1,2,2,2,2,2,2),\qquad S=X^2,\qquad
 T=I_{24}\otimes\operatorname{diag}(1,2)
$$
with tensor powers. The ranks are 49 and 48. At precision $2^n$ the only diagonal entries of $S^n$ to keep are the ones equal to $2^j$ with $j<n$. For $z=1/6$ their number is
$$
 \sum_{j<n}\binom{2n}{j}6^j\le z^{-n}(1+6z)^{2n}=24^n .
$$
Assign each kept entry a distinct one of the $24^n$ labels. Inside that label select a binary word of weight $j$ in the second factor of $T^n$. Use identical partial permutations on rows and columns. Every omitted entry is divisible by $2^n$. This proves the assertion, for example at $\alpha=1/10$ since $\log_2\|S\|_1=\log_2 169<10$.

## 2 · Approaching factor one

Choose $\alpha<\rho<1$. Take an integer $d$ large enough that
$$
 g=(d+1)2^{\rho-1}<d .
$$
Use $X=\operatorname{diag}(1,2^k,\ldots,2^k)$ of size $d$. Take $k$ so large that $\alpha\log_2\|X\|_1<k\rho$, possible since $\log_2\|X\|_1\le k+\log_2 d$. Now choose $r$ sufficiently large and set
$$
 L=\lceil g^r\rceil,\quad S=X^r,\quad
 T=I_L\otimes\operatorname{diag}(1,2^k,\ldots,2^{kr}).
$$
Here the second factor of $T$ has $r+1$ entries, one of each indicated power. We can arrange both $(r+1)L<d^r$ and $c_\alpha(S)<kr\rho$, which proves the strict rank gap.

In $S^n$ keep just the entries $2^{kj}$ with $kj<c_\alpha(S)n$. There are at most
$$
 \sum_{j<\rho rn}\binom{rn}{j}(d-1)^j
 \le 2^{\rho rn}\left(1+\tfrac{d-1}2\right)^{rn}
 =g^{rn}\le L^n .
$$
Give each such entry a distinct label. Since $j\le rn$, write it as the sum of $n$ integers from $0$ to $r$. The corresponding $n$ letters in the second factor give exactly $2^{kj}$. This extra factor is important. An unweighted identity of size $L$ alone would not have supplied the powers of two by partial permutations. As before the omitted entries can be set to zero with the prescribed precision.

## 3 · Why the rank test is independent

Matrix rank itself satisfies the [power test](retention.md). For an integral matrix $Y$ of rank $s$ choose a nonzero $s$-minor. If $B$ of rank $r\le s$ is congruent modulo $2^b$, the determinant of that minor is divisible by $2^{b(s-r)}$ by column expansion. Hadamard gives an upper bound $\|Y\|_2^s$ on its absolute value. Apply this to powers of the matrix with the relative rank of the approximant tending to zero. This also handles the absolute-sum norm by domination. For a finite prime list apply the divisibility estimates to the same minor. This is the matrix argument in [Rodgers Proposition 2.6][r2]. Thus the examples genuinely separate the weakened rule from a valid arithmetic estimate. They do not address equality at the real threshold or imply a failure at any rate above it.

[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md

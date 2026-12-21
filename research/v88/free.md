# V88 · From height-free divisibility to modular comparison

**Status.** Hand proof for review. [Eto v2, Definition 8.3 and the paragraph following Proposition 8.4][eto] ask how the height-free preorder compares with the two-error preorder. One implication follows from a special case of the block idea in [OpenAI ATG Lemma 6.2][subseq]. Below is a direct proof. It uses no spectral comparison theorem.

## 1 · Quantifiers

Take rational tensors $S,T$ on the same finite **nonempty** set of sites, allowing different positive finite alphabets. A copy of $T^n$ means its ordered tensor power. Write $M$ for the [two-error comparison in Eto Definition 4.1][m], with dyadic local matrices of log height $O(n)$ after the accuracy and multiplicity rates are fixed.

Suppose along an unbounded sequence $n$ we have
$$
 S^n=A_n+P_n,\qquad P_n\in 2^{b_n}\mathbb Z\ \text{entrywise},\qquad
 b_n/n\to\infty .
\tag{1}
$$
Here $A_n$ is a sum of $m_n$ rational local images of $T^n$, with $\log_2\max(1,m_n)=o(n)$. **No height bound** on the maps or on $P_n$. A local image uses one matrix per site.

Then
$$
 \boxed{ S\preccurlyeq_M T. }
\tag{2}
$$
In particular $S\preccurlyeq^{\rm free}_2 T$ implies (2). For that premise choose successive lengths at rates $\epsilon=1/j$ and $c=j$. The subsequence condition is already enough. For integral $S$, the proof actually produces all large lengths with just a high error and rational maps of bounded exponential size and denominator before the final dyadic rounding.

## 2 · Repeat one good block

The case $S=0$ is immediate. If $T=0$, a fixed nonzero entry of $S$ raised to the $n$th power has order only linear in $n$, contradicting (1). Henceforth both are nonzero. First take $S$ integral, so both $A_n$ and $P_n$ are integral arrays, regardless of the matrices used.

Fix a copy rate $\epsilon>0$ and an integer accuracy $c\ge1$. Let $D$ be the number of entries of $S$. Choose $0<\delta<1$ so that $\delta\log_2 D<\epsilon/4$. Now fix **one** length $n$ from (1) with
$$
 1/n<\epsilon/4,\qquad
 \log_2\max(1,m_n)/n<\epsilon/4,\qquad
 \delta b_n/n>c+1.
$$
Write $N=nk+r$, $0\le r<n$. Expand $(A_n+P_n)^k S^r$ in ordered words. Discard all words with more than $\delta k$ copies of $P_n$. Since the other factors are integral, the discarded sum is in $2^{cN}\mathbb Z$ entrywise for all sufficiently large $N$.

Use the given $m_n$ images for $A_n$. For $P_n$ use at most $D^n$ images of $T^n$, one per output entry. Project to one nonzero entry of $T^n$ and send it to the desired coordinate with a rational multiplier on one site. Use at most $D^r$ images of $T^r$ for the leftover. The total image count is at most
$$
 2^k\max(1,m_n)^k D^{n\delta k+r}\le 2^{\epsilon N}
$$
eventually. All local matrices here are tensor products, subject to reordering, of members of a fixed finite list. Even if the original maps at the chosen $n$ are gigantic, the entries now have magnitude at most $2^{K N}$ and common denominator dividing $d_0^N$, for fixed $K,d_0$ independent of $N$. The integer $d_0$ need not be a power of two. This explains the order of the choices. Without integrality of $A_n$ this discarding step could lose divisibility.

## 3 · Returning to dyadic maps

Round every entry of every retained matrix to a multiple of $2^{-LN}$ with absolute error at most $2^{-LN}$, for a sufficiently large fixed integer $L$. If there are $s$ sites, $D_T$ entries of $T$ and $U=\max(1,\|T\|_\infty)$, the change in each output entry is at most
$$
 2^{\epsilon N}D_T^NU^N s\,2^{-LN}(2^{KN}+1)^{s-1}.
$$
Indeed expand each entry and telescope the products of the $s$ scalars. This bound is at most $2^{-cN}$ for large $L$ and all large $N$. Keep the original discarded sum unchanged. Combining the rounded matrices over a direct sum of copies gives (2) with the height required there.

For rational $S$ choose a positive integer $d$ with $X=dS$ integral. Equation (1) survives multiplying by $d^n$. To pass back, choose an integer $j>c+1+\log_2\max(1,\|X\|_\infty)$. Use §2 on $X$ at high accuracy $c+j$, obtaining $X^N=Z_N+G_N$ before rounding. Take a dyadic $\theta_N$ of denominator dividing $2^{jN}$ with $0\le\theta_N\le1$ and $|\theta_N-d^{-N}|\le2^{-jN}$. Then
$$
 S^N=\theta_N Z_N+\theta_N G_N+(d^{-N}-\theta_N)X^N.
$$
The middle term is a multiple of $2^{cN}$ and the last term is at most $2^{-(c+1)N}$ in maximum norm. Absorb $\theta_N$ on one site of each retained image. Use the same rounding proof at low accuracy $c+1$. The sum of both absolute errors meets the target. Dividing $G_N$ by the possibly odd $d^N$ would have been incorrect.

## 4 · Consequences and limits

For integral inputs (2) gives the arithmetic multiplier comparison by [Eto Theorem 4.3][m]. For rational tensors at two or more sites the result can be combined with [Gehring's rational blocking theorem][g] under its stated field and block conventions. None of the preceding steps needs that theorem.

For a flat satisfying **(Mod)** as in Eto §8.2, take $S$ integral and $T$ rational nonzero. Clear a denominator of $T$ first, rescaling the original rational maps in (1). The global value of the supply is unchanged. This gives
$$
 \boxed{(\mathrm{Mod})\ \Longrightarrow\ (\mathrm{Mod}^{\rm free}_2).}
$$
The reverse comparison of the raw relations is not being asserted. In particular a small **real** error need not be divisible at 2. Compare the separate argument for [a single accuracy depending on the target](precision.md). That uses a Liouville estimate in place of (Mod).

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[m]: https://hexagonmath.org/pdf/2612.04265v2#page=16
[subseq]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=19
[g]: https://github.com/skippyssk/BlockedTensorComparison/tree/b3e64abf7861aba99c874272d8ba5de159ac6eaa

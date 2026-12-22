# V88 · Recovering the exact optimized loss from products

[Proof](frequencyproof.md) · [One optimizer and the residue field](frequencyjoint.md) · [Checks and limits](frequencychecks.md)

**Claim for review.** Start with a tensor expression using products and direct sums. The earlier [weighted estimate](stabilitybudget.md) gives an upper bound on the loss from the arithmetic estimates of its inputs. At first order the **actual optimized loss** of the whole expression can be recovered exactly by testing integer products of the inputs alone. One must still optimize jointly on each product. The formulas include infinite losses.

## 1 · What is optimized

Fix one homogeneous ordinary plane flat $H$ over a number field and a nontrivial finite place $v$. Let $\mathcal P$ be a nonempty compact family of whole-plane local prices at rate one, dominated by $H+\log N_v$, as in [anchors](anchors.md). A singleton, the support of a fixed admissible law, or **all** such prices are possible choices. We work on nonzero integral tensors and in natural logs. Put
$$
 d_P(X;r)=rH(X;y)-P(X;ry),\qquad D_P(X)=\sup_{r>0}d_P(X;r),\qquad
 D(X)=\sup_{r>0}\min_{P\in\mathcal P}d_P(X;r).
$$
The individual losses are nonnegative and nondecreasing in $r$. Their limits are the finite-place first-order losses of [OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, Corollary 2.2][first] for its systems. For the full family in our setting,
$$
 D(X)=\lim_{\lambda\downarrow0}\frac{H(X)-B_{v,\lambda}(X)}{\lambda}
     =-c_v^*(X).
$$
The first equality uses the dilation $P_\lambda(X;y)=\lambda P(X;y/\lambda)$. The second uses [the pinned derivative](pinderivative.md), so also has the finite congruence interpretation there. This is the loss on integral representatives. The quantity called $L_v$ in that note adds $\log N_v(X)$.

## 2 · Products replacing every direct sum

Form $X$ from finitely many placed integral tensors $X_i$ by products and direct sums. Each direct sum has a fixed common nonempty support of **positive** width. One may collect an entire zero-width sum as a new leaf. Let $a_i$ be the nonnegative coefficients defined by [the weighted tree](stabilityproof.md) at the geometric values $f_i=H(X_i)$. Equivalently, start at the root with weight one, pass the whole weight to **both** children at a product, split it at a direct sum of width $w$ in proportion to $\exp(x/w)$ and $\exp(y/w)$ for the two child prices, and add weights for repeated leaves.

For every such expression,
$$
 \boxed{ D(X)=\min_{P\in\mathcal P}D_P(X)
             =\min_{P\in\mathcal P}\sum_{i:a_i>0}a_i D_P(X_i). } \tag{46}
$$
In the second minimum the same $P$ acts on all the leaves. Now put
$$
 T_n=\bigotimes_{i:a_i>0} X_i^{\otimes\lceil n a_i\rceil},\qquad
 A=\sum_{i:a_i>0}a_i^{-1}.
$$
For each positive integer $n$,
$$
 \boxed{ nD(X)\le D(T_n)\le(n+A)D(X),\qquad
                 D(X)=\lim_{n\to\infty}\frac{D(T_n)}n . } \tag{47}
$$
The upper bound is attained as an inequality with **one** choice of $P$ working for all the lengths. That choice need not minimize the losses on the rounded products. If $D(X)=0$, then every $D(T_n)=0$. If it is infinite, every $D(T_n)$ is infinite.

## 3 · Why the expression can be fixed before the prime

All weights, and thus the list of probe products, depend only on $H$ and the expression. One can sum (47) over any set of finite places with nonnegative weights, using the individual families and allowing infinite total loss. The same relative estimate holds with $D$ replaced by this sum, without an interchange of limits and an infinite sum. This applies in particular to the local-degree weights of the arithmetic comparison. It does not assert one selection across places satisfying an additional global inequality.

Thus, for a given $H$, two choices of compact family with the same optimized first-order losses on all products from a catalogue agree on every expression of the displayed kind. See [the matrix control](frequencyjoint.md) for what this leaves undetermined.

[first]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=14

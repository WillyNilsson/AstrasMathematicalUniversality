# V88 · The finite-distance answer uses integer minors

[Classification](charged.md) · [Global test](chargedglobal.md) · [Carry obstruction](chargedgap.md)

The mean order does not suffice at a fixed positive distance $d$. We compute the full curve. Use the costs in integer units of the valuation and $h=-\lambda\log|\varpi|_v$ as before.

## 1 · A square matrix with one row per character

Only the high part of [the integral basis](chargedproof.md) requires further work. Put $m=\dim E$ and choose coordinates on $E$. Use representatives $0,\ldots,p-1$ separately in each coordinate of $\xi,\alpha\in\mathbb F_p^m$, and put $|\alpha|=\sum_j\alpha_j$. Write
$$
 C_{\xi,\alpha}=\prod_j\binom{\xi_j}{\alpha_j},\qquad
 A_{\xi,\alpha}=\varpi^{D(\xi)+c|\alpha|} C_{\xi,\alpha}.
 \tag{1}
$$
This has the same Smith orders as the high part. Indeed
$$
 \prod_j\zeta^{\xi_j x_j}=\sum_\alpha C_{\xi,\alpha}\pi^{|\alpha|}
    \prod_j\left(\frac{\zeta^{x_j}-1}{\pi}\right)^{\alpha_j}.
$$
The last functions give an integral change of basis invertible modulo $\varpi$. The ratio of $\pi$ to $\varpi^c$ is a unit. Thus (1) follows by column operations. All of these formulas include $m=0$ with one row.

For $1\le k\le p^m$ the sum of the $k$ smallest orders is
$$
 b_k=\min_{|S|=|J|=k}
 \left(\sum_{\xi\in S}D(\xi)+c\sum_{\alpha\in J}|\alpha|
           +c(p-1)\operatorname{ord}_p\det C_{S,J}\right).
 \tag{2}
$$
Use $+\infty$ for a zero determinant. This is the determinantal-ideal characterization of Smith orders, since $\operatorname{ord}_v p=c(p-1)$. Put $b_0=0$. The high price is
$$
 d\log\sum_{k=1}^{p^m}\exp\!\left(-h(b_k-b_{k-1})/d\right).
$$
Add the one-letter prices of the low coordinates by product additivity. The formula uses only the score function and the indicated integer data. Changing the quotient basis leaves the final list of orders unchanged by the preceding derivation.

## 2 · A precise comparison to test

Replace the ring by $\mathbb F_p[[T]]$ and $\varpi$ by $T$ in (1), reducing the **integer binomial coefficients**. Keep the same cost unit $h$. This comparison keeps all the weights and changes the arithmetic on the coefficients. Write $b_k^0$ for the resulting partial sums. Equivalently minimize the first two terms of (2) only over minors invertible modulo $p$.

We have $b_k\le b_k^0$ at every $k$, with equality at the full size since $C$ is unit triangular in a compatible order. Thus the original log price is at least the one in this comparison. It is **strictly larger at every finite $d>0$** if even one of the partial sums differs. Indeed the increasing list of actual orders has smaller initial sums and the same total, hence majorizes the comparison list in decreasing order. Apply strict convexity of $s\mapsto e^{-hs/d}$ and the strict case of the finite majorization inequality. Alternatively the difference of the sums of $(t-s)_+$ over the two lists is nonnegative at every $t$, and positive on an interval if their partial sums differ. This follows by maximizing $kt-b_k$ or $kt-b_k^0$ over $k$ including zero. Integrate against $(h/d)^2e^{-ht/d}$ on $t\ge0$ to obtain the same strict conclusion.

The [next example](chargedgap.md) gives strict inequality at each prime, with an unbounded discrepancy in a partial sum in units of $hc$. This is an obstruction to replacing the mixed-characteristic **matrix** by its indicated equal-characteristic model. It does not show two different prices disagreeing on a fixed matrix, or rule out other ways of encoding the necessary information in the residue field.

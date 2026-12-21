# V88 · From local generation to one global equality

[Minimum cost](charged.md) · [Integral basis](chargedproof.md) · [Balanced rows](rowtest.md) · [Complete two-site price](chargedminors.md)

## 1 · A comparison that does not depend on which price was selected

Take any two lists $U,V$ with the same full record at $a$ and one common receiver. Write $U\cup V$ for the list retaining both outputs. A local price with positive rate and the two-site direct-sum rule satisfies, at **any one** distance $d>0$,
$$
 P_d(U\cup V)=P_d(U)\quad\Longleftrightarrow\quad
 \tau_U(g)\le\tau_V(g)\ \text{for all }g .
 \tag{1}
$$
In one direction, supply every requested row and project back by the constant coordinates. In the other, the enlarged lattice contains the old one. Strict inclusion either increases the rank or decreases some sorted Smith exponent without increasing any of the old ones, by [the tests modulo all powers](alphabetchecks.md). In the rank-increase case the same tests count extra exponents after padding by infinite costs. Both changes increase the sum of exponentials strictly. Use the integral theorem on each requested row. Requiring both directions gives equality of the functions $\tau$.

The same criterion applies receiver by receiver for a finite collection of lists on the same variable with the full record retained, if equality of the joined and original price is requested for **every placement**. Sufficiency follows by taking the product of the integral maps. For necessity place the chosen receiver at distance $d$ and every other receiver at $a$. Those other records can be generated from the full input by integral point maps there, and erased by taking constant coordinates. One can instead use limits of distinct placements under the wire movement bound. This gives no claim of necessity at a single prescribed geometry with several separated receivers.

## 2 · An index with two contributions

Suppose now that the forms span $X^*$ and let $N=p^r$. Write $j(M)$ for the local length of $R^N/\Lambda_M$. From (1) of [the proof](chargedproof.md),
$$
 \boxed{\quad
 \frac{j(M)}{N}
 = \frac{p-1}{2}\sum_{s=0}^{c-1}\big(r-\dim L_s\big)
    +\frac1N\sum_{g\in X^*}(\tau(g)-c)_+ .
 \quad}
 \tag{2}
$$
The low factors have one-letter Smith orders $0,t_j,\ldots,(p-1)t_j$. Indeed their unscaled Vandermonde matrices are units modulo $\varpi$. The high characters without the factors $\varpi^{D(\xi)}$ give a product of one-letter Fourier matrices, with each factor's orders $0,c,\ldots,(p-1)c$ by the same calculation at the threshold. In a tensor product the mean order adds. Multiplying the rows by the character factors adds the mean of $D$ to the mean order, by determinants. The sum of $\min(t_j,c)$ on the greedy basis is the displayed rank sum. Each element of the quotient has the same number of lifts.

In particular the drop in mean order from the basis alone to all the reports is the mean of $D_B-D$ on $E$. Formula (2) reads just the determinant. It need not give the intermediate Smith orders.

## 3 · One prime without interference from infinity

For the global experiment choose $K=\mathbb Q(\zeta,\varpi)$ with $\varpi^c=\zeta-1$ and the reports as in [the statement](charged.md). The polynomial $\Phi_p(1+T^c)$ is Eisenstein at $p$ with constant $p$, hence gives degree $c(p-1)$ and one totally ramified prime over $p$. Here $n_v=1$. The root is a unit at all other finite places. All columns are integral. Away from $p$ each univariate report is invertible on its alphabet by the Vandermonde determinant, since distinct roots differ by units there. With full span, the row lattice is the full lattice at every such place.

Apply [the balanced stack](rowtest.md) with $M$ the original matrix and $B$ the joint matrix after any additions. The roles of these matrices put the report alphabet at the row site. Clear by a power of $p$ large enough, since the finite quotient is supported over $p$. Let $\Delta_d$ be the resulting difference of total arithmetic margins. The two infinite costs cancel at each embedding. Thus
$$
 \Delta_d=P_d(U\cup V)-P_d(U),\qquad
 \lim_{d\to\infty}\Delta_d=h\,\frac{j(M)-j(B)}N.
 \tag{3}
$$
This computes the exact local supply test (1) through two global measurements. The normalized limit is also strict whenever supply fails. Applying it to single additional reports recovers the entire cost function on the fixed set of input coordinates.

These arguments are common to either source once the calibrated local and global data of [the comparison](synthesis.md) are given. They use no height estimate on the arrays and no optimality of the witnesses. The ability to measure this invariant on a common family does not give a procedure selecting a witness on other inputs.

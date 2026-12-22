# V88 · Simultaneous readings over one number field

[Statement](unitrow.md) · [Rational argument](unitrowproof.md) · [Checks and handoff](unitrowchecks.md)

This is a hand argument. Fix $K$, write $d=[K:\mathbb Q]$, $O=\mathcal O_K$ and let $\mathfrak D$ be the different. Assume the rational restriction satisfies (Err). With $d(u),H$ as in the [statement](unitrow.md), there are constants $C_0,C_1,C_2\ge 1$ depending only on the field such that
$$
 \begin{split}
 B&=\log(C_0\max(1,H(u)/q)),\qquad C_0\ge12,\\
 d(u)&>\Delta(1+\log(12B))
 \quad\Longrightarrow\quad I_{C_1 q^{11}}(u)=O
 \end{split}
$$
and under the same hypothesis one row of norm $H(h)\le C_2 q^{11+12d}$ kills $u$ with $h\cdot D=1$. The argument uses [ascent §1, condition 2](ascent.md) for all proper nonzero ideals, obtained there by hand from the rational test.

## 1 · Trace duality and the size of the modulus

Work on $V=K\otimes_\mathbb Q\mathbb R$ with a Euclidean norm from a fixed integral basis and use the square sum norm on $V^N$, $N=q^4$. This is equivalent to $H$ with constants depending only on $K$, since the per-coordinate change of basis is fixed and there are at most $d$ embeddings. Every linear functional is uniquely $x\mapsto\operatorname{Tr}(\eta\cdot x)$ with $\eta\in V^N$ by nondegeneracy. Its Euclidean dual norm is comparable with $H(\eta)$ for the same reason. The dual for integer products with
$$
 V u+\mathfrak a^N
$$
consists of those $\eta\in(\mathfrak a^{-1}\mathfrak D^{-1})^N$ with $\eta\cdot u=0$. Here $\mathfrak a^N$ in the subgroup means the Cartesian product. Indeed integrality against a full lattice gives exactly the trace-dual lattice in $K$, by solving in a rational basis. Trace duality with the whole $V$ forces the stated zero. No complex conjugation is used in the $K$-valued dot.

Choose a dual cutoff $R'=C q^{11}$ so large that [the effective Kronecker theorem][torus] in dimension $dN$ gives $H$-distance at most $q/8$ whenever all dual vectors of Euclidean length at most $R'$ have integral products with the target. This is possible since $(dN)^3/R'=d^3q/C$.

For a prime $\mathfrak p$ of sufficiently large norm there is $\beta\in\mathfrak p^{-1}$ satisfying
$$
 \max_v |1-2\beta_v|\le 1/3 .
$$
Indeed the lattice $\mathfrak p^{-1}$ has covolume $\operatorname{covol}(O)/\mathrm N\mathfrak p$. Minkowski's convex body theorem on a ball gives nonzero $\gamma$ in this lattice of house $O_K((\mathrm N\mathfrak p)^{-1/d})$. Round $1/(2\gamma)\in V$ into $O$ with house error bounded by a fixed fundamental domain. Multiplication by $\gamma$ gives the desired $\beta$. Only finitely many primes remain.

## 2 · Two applications of the same dual test

Suppose $I_{C_1q^{11}}(u)\subseteq\mathfrak p$.

* **Large primes.** Use $\mathfrak a=O$ and target $\beta D$. For a short dual $\eta$, multiply it in turn by each member of a fixed finite generating set of $\mathfrak D$. This gives integral annihilators of $H$-size at most $C_1q^{11}$ if $C_1$ is sufficiently large, independently of $\mathfrak p$. Thus $\mathfrak D(\eta\cdot D)\subseteq\mathfrak p$ and $\beta(\eta\cdot D)\in\mathfrak D^{-1}$. Its trace is integral.
* **Remaining primes.** Use $\mathfrak a=\mathfrak p$ and target $D$. Multiply by generators of $\mathfrak p\mathfrak D$. The same reasoning gives $(\mathfrak p\mathfrak D)(\eta\cdot D)\subseteq\mathfrak p$, hence $\eta\cdot D\in\mathfrak D^{-1}$. The cutoff $C_1$ may be enlarged simultaneously for these finitely many primes.

Obtain an approximating element $cu+z$ of the indicated subgroup. Reduce $c$ into a bounded fundamental region modulo $\mathfrak a$ and absorb the integral part times $u$ into $z$. Approximate $c$ in $V$ by an element of $K$, increasing the error to strictly less than $q/6$ and keeping its house at most $C_*$ depending only on $K$. This uses the rational coordinates of $K$ in an integral basis.

In the first case set $T=2cu$, $G=2z$. In the second set $T=cu$, $G=z$. In both cases $G$ belongs entrywise to a proper nonzero ideal, $H(T)\le2 C_* H(u)$ and $H(D-T-G)<2q/3$. The large-prime estimate uses the bound on $1-2\beta$. In particular $c\ne0$. Indeed each matching entry of $D-G$ is a nonzero algebraic integer with product of absolute values over all embeddings at least one. Its average squared absolute value is at least one. Sum over the $q^2$ matching entries to get $H(D-G)\ge q$.

Take $C_0\ge12\max(1,C_*)$. Apply the relative bound in [ascent §1](ascent.md) with $u_T=H(T)/q$, $u_L=H(D-T-G)/q$. We have $e^{-B}u_T\le1/6$ and $u_L<2/3$, giving $d(u)\le\Delta(1+\log(12B))$. This contradicts the strict deficit assumption. Every proper ideal is in a nonzero prime, so the claimed unit ideal follows.

## 3 · Returning an element equal to 1

Multiply the short integral rows by each element of a fixed integral basis. Their readings now generate $O$ as an additive group. The resulting rows have norm $O_K(q^{11})$, and the reading coordinates in that basis have absolute value $O_K(q^{12})$ by Cauchy–Schwarz. Choose $d$ independent reading columns forming a matrix $B_0$. Write $M=|\det B_0|\le O_K(q^{12d})$.

The quotient $\mathbb Z^d/B_0\mathbb Z^d$ has order $M$. A shortest sum of signed reading columns giving the class of 1 has at most $M-1$ terms. Its partial sums including zero are distinct. The difference between 1 and this sum has coordinates $O_K(M q^{12})$ and lies in the column lattice. By the adjugate formula the coefficients on $B_0$ are integral and $O_K(q^{12d})$, since each cofactor is $O_K(q^{12(d-1)})$ and the denominator is $M$. The corresponding combination of rows has the stated norm and exact reading. No uniformity in the field is asserted.

[torus]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L85-L91

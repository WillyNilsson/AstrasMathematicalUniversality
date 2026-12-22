# V88 · What can be measured on the same substitute?

[Construction](repeat.md) · [Finite proof](repeatproof.md) · [Checks and limits](repeatchecks.md)

Suppose (Err) fails. Fix $1<\theta<2$ and use the arrays $S$, degree $k$ and target $D$ of (35)–(36).

## 1 · Arbitrary matrix dimensions

For any rectangular matrix $M$ of integer polynomials of degree at most $k$ and total coefficient mass at most $e^{t^\theta/2}$ in **each row**, we have
$$
 \operatorname{rank}_{\mathbb Q} M(S)\ \ge\ e^{-O_L(k)}
                         \operatorname{rank}_{\mathbb Q} M(D). \tag{37}
$$
This holds simultaneously for any finite output dimensions. In particular the loss in log rank for positive target rank is $O_L(\log t)=o(t)$.

**Proof.** View the polynomials as integer linear forms on the array of all ordered monomials through degree $k$, including the constant 1. Put $b=\lfloor e^{t^\theta/2}\rfloor$. Every integer linear combination of these coordinates of mass at most $b^2$ satisfies the implication in (35). The absolute values of the coordinates on $S$ are bounded by $H'=\max(1,|S|_\infty)^k$. By [the matrix inequality (29)](matrixread.md),
$$
 (b+1)^{\operatorname{rank} M(D)}
 \le (2b^2H'+1)^{\operatorname{rank} M(S)} .
$$
Here $\log(b+1)\ge t^\theta/2$ and $\log H'=O_L(t^\theta k^3 (2(L+1))^k)$ by (36). This proves (37). With the entire construction run at **fixed** $k$ the bound is a positive constant fraction. We make no constant-fraction claim for the growing-degree array.

## 2 · Fixed tensor observations

Fix a finite output format over $\mathbb Q$, an ordinary spectral plane $J$ and a placement $y$ for its output indices. Use natural log prices and write $j$ for the resulting price with the value at zero reset to zero for this observation. We may instead take $j$ to be the **pointwise supremum** of any one fixed nonempty collection of such normalized prices at $y$. This is an observable in its own right. We do not represent it by a single spectral plane.

Let $\Phi$ vary over all maps into this format with integer polynomial coordinates of degrees bounded by $d_P=o(\log t)$ and coefficient masses at most $W_P\ge1$ with $\log W_P=o(t^\theta)$. Then
$$
 \lim_{P\to\infty}\ \sup_\Phi
       \big(j(\Phi(D))-j(\Phi(S))\big)=0 . \tag{38}
$$
One can choose $\Phi$ after seeing $S$. The same $S$ works for each fixed choice of observation. The size from which a prescribed accuracy holds can depend on that choice.

**Proof.** For $a\ge0$ the set $\{v:j(v)\le a\}$ is closed in the rational Zariski topology. For one price this is [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, Lemma 2.1][closure]. To recall the argument, if $v$ is in the closure, $v^{\otimes r}$ lies in the span of $u^{\otimes r}$ from the set. Every linear equation of that span pulls back to a polynomial. For $m$ output entries the span has dimension at most $(r+1)^m$ by counting monomials. Thus the price of $v^{\otimes r}$ is at most $ra+\Delta_y m\log(r+1)$ by the sum estimate, with $\Delta_y$ the fixed sum scale. Divide by $r$ and take the limit. The single-site case is immediate. Intersect these closed sets for a supremum.

By the Hilbert basis theorem each such closed set is cut out on rational points by finitely many integer polynomials. If an equation has degree $d$ and mass $C$, its composition with $\Phi$ has degree at most $d\,d_P$ and mass at most $C W_P^d$. For large $P$ these fit (35). Therefore
$$
 j(\Phi(S))\le a\quad\Longrightarrow\quad j(\Phi(D))\le a
$$
for each fixed threshold, eventually uniformly over the maps. Prices are bounded above in fixed format and placement by routing the indices to one point. Use a finite mesh of thresholds on this interval, then let its spacing tend to zero. Constant maps attain zero difference.

We can also take a supremum of the **difference** in (38) over placements in a fixed compact set for the given observer or given family. Moving index $i$ of dimension $m_i$ by distance $\rho_i$ changes either price by at most $\sum_i\rho_i\log m_i$ by routing wires in both directions. Use a finite net. No such approximation in the space of all individual prices is assumed.

## 3 · A converse with a single two-site observation

If (Err) holds, every candidate at any fixed positive fractional discount and sufficiently large size admits a map to a $2$ by $2$ matrix with output prices **separated by $\log 2$** at distance one. Indeed choose the [unit row](unitrow.md) $h$ and put $\Phi(v)=\operatorname{diag}(1,h\cdot v)$. The output rank is one on $S$ and two on $D$. This works for every ordinary observer. The mass is polynomial in $P$.

Thus a uniform positive separation for one fixed observation at arbitrarily large sizes for each discount would suffice. To use (38) on growing tensor formats or on arbitrary varying individual prices one needs more control. Closedness alone gives no uniform degree or coefficient estimates in those parameters. Nor does (35) compare approximate zeros or arbitrary real-valued tests.

[closure]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=9

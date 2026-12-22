# V88 · Two errors at one prescribed modular price

**Status.** Hand theorem for review. The references for comparison are [OpenAI, *Arithmetic tensor geometry* (ATG), Theorems 8.1 and 8.3, Corollary 8.4][atg], and [Eto v2 §5.5][eto]. ATG uses a supremum over ordinary geometries, and obtains one probability measure for the simultaneous correlation tests. Here the plane and **one arbitrary modular geometry over a number field** are fixed first. We also enlarge the class of targets from products of shared labels to signed abelian code tensors. We do not claim priority, equality of all geometries, or a proof of modularity from Euclidean geometry.

[Arithmetic input](boundaryprice.md) · [Code and grid](dualgrid.md) · [Estimate](tilebound.md) · [One complex geometry](cosine.md) · [Checks and limits](portchecks.md)

## 1 · The question

How much can the measured cost of a signal fall if two different kinds of error are allowed at once? One adds a small vector of coefficients. The other adds arbitrary multiples of a large modulus. A classical example of the signal is a collection of random labels, each copied to several sites. The positions of the sites matter. In arithmetic one wants an estimate that holds after choosing the geometry, even if a different choice assigns more value to the approximation.

Let $F$ be any modular flat over a number field $K$ on the Euclidean plane. This means the ordinary log functional with [unblocked modular monotonicity on all finite supports](modular.md), equivalently an AAC functional on $\mathcal O_K$ after matching the wire metric. We need neither homogeneity nor minimality of $F$. Put $F(0)=-\infty$ in value inequalities. Use natural logs. For the finite set of sites $S$ write $\Delta$ for half its convex hull perimeter, with the length convention on a segment.

A target $Y$ has one alphabet $A_j$ per leg, each a finite abelian group. Fix a subgroup $C\le\prod_j A_j$. Allow an arbitrary sign on each word of $C$, and put zero elsewhere. Affine cosets work by permuting bases. Use [the directional formula](dualgrid.md)
$$
 w=\int \sum_j a_j(v)\langle v,x_j\rangle\,d\sigma(v),\qquad d\sigma=d\theta/2 .
$$
Here $x_j$ are the placements, $v=(\cos\theta,\sin\theta)$, and $a_j(v)$ is the increase in log projection size of $C$ on adding $j$ in order of decreasing projection. For all plus signs this is the common ordinary geometric value by [ATG Appendix A][codes]. For arbitrary signs we use it as a lower bound. Products of independent shared labels are included, with
$$
 w=\sum_i \Delta(S_i)\log q_i
$$
for labels of size $q_i$ on supports $S_i$.

## 2 · A form directly comparable to ATG

Suppose
$$
 Y=Z+L+G,\qquad D^B Z\text{ integral},\qquad G\in D^Q\mathcal O_K
 \quad\text{entrywise},
$$
where $D\ge2$ is any integer, $B\ge0,Q\ge1$ are integers and all tensors are over $K$. Write
$$
 \epsilon=\max_{z\mid\infty}\frac{\|L\|_{2,z}}{\|Y\|_2},\qquad
 \alpha=\log_2(1+3\epsilon),\qquad
 \beta=\frac B{B+Q},\qquad \theta=1-\alpha-\beta .
$$
For $\theta>0$ the same $F$ satisfies
$$
 \boxed{\quad
 \theta\big(w-F(Z)\big)\ \le\
 \alpha (F(L)-w)_+ + \beta(F(G)-w)_+ +
 \Delta\,\mathcal H(\theta,\alpha,\beta).
 \quad}
\tag{1}
$$
Here $\mathcal H(p)=-\sum p_i\log p_i$ and $0\log0=0$. The approximation $Z$ is necessarily nonzero. The logarithm defining $\alpha$ is binary in every unit convention. In particular every integral $Z$ congruent to $Y$ modulo any proper nonzero ideal has $F(Z)\ge w$ by §3. For an unsigned target over $\mathbb Q$ in the square with independent crossing wires this recovers the full modular price, which is already known for modulus two by [Eto Theorem 7.11][square].

One may **decrease** $\alpha$ to
$$
 \max_{z\mid\infty}\ \inf_{r>1}
 \frac{\log M_z(r)}{\log r},\qquad
 M_z(r)=\max_{|t|=r}\frac{\|(Y-L)_z+tL_z\|_2}{\|Y\|_2}.
\tag{2}
$$
For real embeddings use the complexified coefficient space in (2). The bound at $r=2$ gives the displayed $\alpha$ by the triangle inequality. If $(Y-L)_z$ and $L_z$ are orthogonal at each embedding, (2) is **$\epsilon^2$**. Indeed $M_z(r)^2=1+(r^2-1)\epsilon_z^2$, so convexity of $\log M_z$ in $\log r$ and the derivative at $r=1$ give the infimum. For $G=0$, (1) holds with $\beta=0$ regardless of denominators. In that case [the cosine bound](cosine.md) for unsigned targets is often sharper.

## 3 · The bound before relaxing the terms

For nonnegative fractions $a,u$ with $a+u<1$ define
$$
 \mathcal B_F(a,u)=
 \max_{\substack{p_Z+p_L+p_G=1,\ p_i\ge0\\p_L\le a,\ p_G\le u}}
 \left\{\sum_i p_i F(i)+\Delta\mathcal H(p)\right\}.
\tag{3}
$$
Here $i$ denotes one of $Z,L,G$. A positive fraction of a zero tensor is excluded, and an empty maximum is $-\infty$. The conclusion is
$$
 \boxed{w\le\mathcal B_F(a,u).}
\tag{4}
$$
Take $a$ as in (2), $u=B/(B+Q)$ for the integer-power example, or use the following more general data. Take nonzero integral ideals $\mathfrak a,\mathfrak b$ with $G$ in $\mathfrak a$ and $Z$ in $\mathfrak b^{-1}$ entrywise. Then $L$ also lies in $\mathfrak b^{-1}$. Let $d=[K:\mathbb Q]$ and put
$$
 g_{\mathfrak p}=
 \big(u\operatorname{ord}_{\mathfrak p}\mathfrak a-
 (1-u)\operatorname{ord}_{\mathfrak p}\mathfrak b\big)
       \log|\mathcal O_K/\mathfrak p|/d,
 \qquad g=\sum_{\mathfrak p}g_{\mathfrak p},\qquad
 g_-=\sum_{\mathfrak p}\min(0,g_{\mathfrak p}).
$$
For each infinite place choose $r_z>1$ and let $e_z=\log M_z(r_z)-a\log r_z$. It suffices that
$$
 \boxed{\ \sum_{z\mid\infty} n_z e_z < g_-,
       \qquad \sum_{z\mid\infty} n_z (e_z)_+ < g,\quad
 n_z=[K_z:\mathbb R]/d.\ }
\tag{5}
$$
For $G=0$ take $u=0$, drop all ideal conditions and require just $\sum_z n_z e_z<0$. These sufficient conditions extend to limits of qualifying cutoffs by compactness of the simplex. In the integer-power example take both cutoffs slightly larger than (2) and $\beta$. Then every $e_z<0$, every $g_{\mathfrak p}\ge0$, and $g>0$. Pass to the limit. The same applies with powers of any one proper ideal. Equality in a general non-strict version of (5) without a qualifying limit is **not** asserted.

To deduce (1), the only case to consider is $w>F(Z)$. For any feasible $p$ witnessing (4),
$$
 w-F(Z)\le
 \frac{p_L (F(L)-w)_+ +p_G(F(G)-w)_+ +\Delta\mathcal H(p)}{1-p_L-p_G}.
$$
The right hand side is nondecreasing in $p_L$ and $p_G$ separately. For the entropy term put $x=p_L/p_Z$, $y=p_G/p_Z$. Then the quotient is $(1+x+y)\log(1+x+y)-x\log x-y\log y$, increasing in both arguments. Set the two fractions to their caps. This last relaxation follows ATG §8.2.

## 4 · Why one price is enough

The proof [takes one minimal AAC functional below the specified $F$](boundaryprice.md). It retains the plane and gives an arithmetic lower bound for an integral array at the boundary of a large network. The original OpenAI [flux argument][flux] gives the geometric lower bound on the ideal boundary, where no error remains. A pair of elementary arithmetic comparisons then controls the actual boundary in the **same minimal functional**. Its tile costs are bounded above by the chosen $F$. No maximizing functional is selected on any tile, approximation or correction.

This also explains the scope. The proof uses the shared arithmetic input for a minimal minorant, and the geometric lower bound for these particular targets. It does not show that the given $F$ itself passes the uniform Liouville test on arbitrary arrays, or that its local distributions agree with any chosen comparison.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=27
[flux]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=23
[codes]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=25
[square]: https://hexagonmath.org/pdf/2612.04265v2#page=35
